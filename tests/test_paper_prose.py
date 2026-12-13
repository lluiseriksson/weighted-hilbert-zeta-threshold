"""Prose audit of paper/main.tex: no hyphens or dashes outside mathematics."""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def prose_dashes(tex):
    body = tex.split("\\begin{document}", 1)[1]
    body = re.sub(r"%.*", "", body)
    for env in ("equation", "align", "align\\*", "equation\\*"):
        body = re.sub(r"\\begin\{%s\}.*?\\end\{%s\}" % (env, env), " ", body, flags=re.S)
    body = re.sub(r"\\\[.*?\\\]", " ", body, flags=re.S)
    body = re.sub(r"\$[^$]*\$", " ", body)
    body = re.sub(r"\\(label|ref|eqref|cite|bibitem|href|url|begin|end)(\[[^\]]*\])?\{[^}]*\}", " ", body)
    hits = [m.start() for m in re.finditer("[-\u2013\u2014]", body)]
    return [body[max(0, h - 30):h + 30] for h in hits]


def test_no_dashes_in_prose():
    with open(os.path.join(ROOT, "paper", "main.tex"), encoding="utf-8") as fh:
        tex = fh.read()
    assert prose_dashes(tex) == []


def test_NEG_prose_audit_detects_dash():
    fake = "\\begin{document} a well-known fact $x-y$ \\end{document}"
    assert len(prose_dashes(fake)) == 1
