"""Prints the modules in an order in which they can be compiled (imports first)."""
import pathlib, re
root = pathlib.Path(__file__).parent
done = []
def visit(m):
    p = root / (m.replace(".", "/") + ".lean")
    if m in done or not p.exists():
        return
    for line in re.findall(r"^import (.+)$", p.read_text(encoding="utf8"), flags=re.M):
        for k in line.split():
            visit(k)
    done.append(m)
visit("Check")
print("\n".join(m.replace(".", "/") for m in done))
