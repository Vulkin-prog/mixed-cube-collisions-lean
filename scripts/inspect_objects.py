"""Run Lean's declaration comparison and dependency audit inside lake env."""

import os
from pathlib import Path
import subprocess
import tempfile


def inspection_path(folder):
    """Reuse all Mathlib proofs, without mapping its unused compiler IR on constrained Linux hosts."""
    original = os.environ["LEAN_PATH"]
    limit = Path("/proc/sys/vm/max_map_count")
    if not limit.is_file() or int(limit.read_text()) > 100000:
        return original
    base = next((Path(p).resolve() for p in original.split(os.pathsep)
                 if (Path(p) / "Mathlib" / "Init.olean").is_file()), None)
    if base is None:
        return original

    count = 0
    for obj in [base / "Mathlib.olean", *(base / "Mathlib").rglob("*.olean")]:
        for suffix in ("", ".server", ".private"):
            src = Path(str(obj) + suffix)
            if not src.is_file():
                continue
            dst = folder / src.relative_to(base)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.symlink_to(src)
            if not dst.samefile(src):
                raise OSError(f"Unexpected link target for {src}")
            count += 1
    print(f"Inspecting with {count} links to the original Mathlib object files.", flush=True)
    return str(folder) + os.pathsep + original


def main():
    with tempfile.TemporaryDirectory(prefix="lean-inspection-") as path:
        try:
            search = inspection_path(Path(path))
        except OSError as exc:
            print(f"Using the standard Lake path for inspection ({exc}).", flush=True)
            search = os.environ["LEAN_PATH"]
        env = dict(os.environ, LEAN_PATH=search)
        for args in (["Constants.lean", "public"], ["Constants.lean", "full"],
                     ["DependencyAudit.lean"]):
            subprocess.run(["lean", "--run", "scripts/" + args[0], *args[1:]], env=env, check=True)


if __name__ == "__main__":
    main()
