"""Static submission checks; run before lake build. No third-party Python dependencies."""
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
files = []
for base, dirs, names in os.walk(ROOT, followlinks=False):
    dirs[:] = [name for name in dirs if name not in {".lake", ".git", "__pycache__"}]
    files.extend(Path(base) / name for name in names)
lean_files = [p for p in files if p.suffix == ".lean"]
assert lean_files
for p in lean_files:
    assert not p.is_symlink(), p
    text = p.read_text(encoding="utf8")
    assert text.startswith("module\n"), f"Missing module header: {p}"
    assert len(text.splitlines()) <= 10000, p
    if p.name != "Challenge.lean":
        # Ignore comments before checking proof-hole and custom-axiom keywords.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code), p
challenge = ROOT / "Challenge.lean"
assert len(challenge.read_bytes()) <= 100 * 1024
assert len(challenge.read_text(encoding="utf8").splitlines()) <= 1000
assert all(line.split()[-1].startswith(("Mathlib.", "Init", "Std", "Lean"))
           for line in challenge.read_text(encoding="utf8").splitlines() if "import " in line)
assert (ROOT / "lakefile.toml").is_file() and not (ROOT / "lakefile.lean").exists()
manifest = json.loads((ROOT / "lake-manifest.json").read_text())
for dep in manifest["packages"]:
    assert dep["type"] == "git", dep
    assert re.fullmatch(r"[0-9a-f]{40}", dep["rev"]), dep
    assert re.fullmatch(r"https://github.com/[^/]+/[^/?#]+", dep["url"]), dep
config = json.loads((ROOT / "comparator.json").read_text())
assert config["challenge_module"] != config["solution_module"]
assert config["theorem_names"] == ["BCGSubmission.counterexamples"]
assert set(config["permitted_axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}
assert not set(config) - {"challenge_module", "solution_module", "theorem_names",
                          "definition_names", "permitted_axioms", "enable_nanoda"}
assert (ROOT / "formalization.yaml").is_file()
assert "Apache License" in (ROOT / "LICENSE").read_text(encoding="utf8")
assert not any(p.suffix in {".olean", ".ilean", ".a", ".bc", ".dll", ".o", ".obj", ".so", ".trace"}
               for p in files)
print(f"Static package checks passed: {len(lean_files)} Lean modules; pinned Git dependencies; conventional layout.")
