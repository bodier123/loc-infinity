"""Copy only proof sources from a commit into the fresh verification tree."""

from pathlib import Path
import re
import subprocess
import sys


def stage(repo: Path, revision: str, dest: Path) -> None:
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Expected a full commit SHA")

    def git(*args: str) -> bytes:
        return subprocess.check_output(["git", "-C", str(repo), "--no-replace-objects", *args])

    if git("cat-file", "-t", revision).strip() != b"commit":
        raise ValueError("Expected a commit")
    entries = git("ls-tree", "-rz", "--full-tree", revision, "--", "Solution.lean", "Solution")
    files = {}
    for item in entries.split(b"\0"):
        if not item:
            continue
        info, raw = item.split(b"\t", 1)
        mode, kind, sha = info.split()
        name = raw.decode("ascii")
        if mode not in (b"100644", b"100755") or kind != b"blob":
            raise ValueError("Proof files must be regular files")
        if not re.fullmatch(r"Solution(?:/[A-Za-z_][A-Za-z_0-9]*)*\.lean", name):
            raise ValueError("Expected Lean modules under Solution/")
        files[name] = sha.decode("ascii")
    if "Solution.lean" not in files:
        raise ValueError("Missing Solution.lean")
    for name, sha in files.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(git("cat-file", "blob", sha))
    print(f"Staged {len(files)} Lean files at {revision}")


if __name__ == "__main__":
    stage(Path(__file__).resolve().parents[2], sys.argv[1], Path.cwd())
