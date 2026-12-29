"""Create the two-layer record diagram, in vector form, with ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

out = Path(__file__).with_name("records.pdf")
c = canvas.Canvas(str(out), pagesize=(440, 111), invariant=1)
c.setTitle("Which blocks supply the two records")
c.setAuthor("enriquegil50 with OpenAI Codex")
ink, grey, rule = "#152C42", "#4A5D6A", "#AEC0C9"
outer, inner = "#215683", "#11776D"

def label(x, y, value, size=9, bold=False, colour=ink):
    c.setFillColor(HexColor(colour))
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    c.drawString(x, y, value)

def blocks(x, y, filled, shade):
    for j in range(10):
        active = j in filled
        c.setFillColor(HexColor(shade if active else "#F5F8F9"))
        c.setStrokeColor(HexColor(shade if active else rule))
        c.setLineWidth(.55)
        c.rect(x + 12*j, y, 9.5, 11, stroke=1, fill=1)

for pos, title, child_l, child_r, shade in [
        (64, "Outer pair", "all blocks", "list", outer),
        (18, "Inner pair", "list", "all blocks", inner)]:
    label(3, pos+2, title, 10, True, shade)
    for x, word in [(83, child_l), (271, child_r)]:
        blocks(x, pos, range(10) if word == "all blocks" else [1, 5, 8], shade)
        label(x, pos-12, word, 8.5, colour=grey)

for x, name in [(83, "Outer step"), (271, "Inner step")]:
    label(x, 96, name, 10, True)
c.setStrokeColor(HexColor(rule))
c.setLineWidth(.6)
c.line(3, 86, 435, 86)
c.line(237, 7, 237, 105)
c.showPage()
c.save()
