"""Build the exact F2 theorem in an empty directory and audit its dependencies."""
import os
import pathlib
import re
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
ORDER = ("HunterNumberInterval", "F2Win", "F2Loss", "F2Small", "F2Reflect",
         "F2Bounds", "F2Unit", "F2Classification")
NAME = "HunterNumberInterval.F2Win.classification"


def main():
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=d, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
        for mod in ORDER:
            src = (ROOT / (mod + ".lean")).read_text()
            if mod.startswith("F2") and re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b", src):
                raise ValueError("Unexpected proof construct in " + mod)
            if mod == ORDER[-1]:
                src += "\n#print axioms " + NAME + "\n"
            pathlib.Path(d, mod + ".lean").write_text(src)
            print("Checking", mod, flush=True)
            result = subprocess.run(["lean", "-j2", "-o", mod+".olean", mod+".lean"],
                                    cwd=d, env=env, capture_output=True, text=True)
            out = result.stdout + result.stderr
            if result.returncode or "sorryAx" in out or "declaration uses 'sorry'" in out:
                raise RuntimeError(out)
        expected = "'" + NAME + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in " ".join(out.split()):
            raise RuntimeError(out)
        print(expected)


if __name__ == "__main__":
    main()
