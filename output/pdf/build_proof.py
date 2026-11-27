"""Build the two-page A389150 proof with Python 3 and ReportLab.

Run: python build_proof.py
Use --release for the named manuscript with contribution and literature notes.
The PDF is written next to this source. All neighbor factorizations and
all edges in the printed table are computed using exact integer arithmetic.
"""

from argparse import ArgumentParser
from math import gcd, isqrt
from os import environ
from pathlib import Path

import reportlab
from reportlab.lib import colors
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph


parser = ArgumentParser(description=__doc__)
parser.add_argument("--release", action="store_true", help="build the public release draft")
release = parser.parse_args().release
HERE = Path(__file__).resolve().parent
FONTS = Path(reportlab.__file__).resolve().parent / "fonts"
SYSTEM_FONTS = Path(environ.get("WINDIR", "C:/Windows")) / "Fonts"
font_pairs = [
    (SYSTEM_FONTS / "segoeui.ttf", SYSTEM_FONTS / "segoeuib.ttf"),
    (Path("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"),
     Path("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf")),
    (Path("/System/Library/Fonts/Supplemental/Arial.ttf"),
     Path("/System/Library/Fonts/Supplemental/Arial Bold.ttf")),
    (FONTS / "Vera.ttf", FONTS / "VeraBd.ttf"),
]
regular, bold = next((r, b) for r, b in font_pairs if r.exists() and b.exists())
for name, filename in (("Vera", regular), ("VeraBold", bold)):
    pdfmetrics.registerFont(TTFont(name, str(filename)))
pdfmetrics.registerFontFamily("Vera", normal="Vera", bold="VeraBold")
has_congruence_sign = 0x2261 in pdfmetrics.getFont("Vera").face.charToGlyph

INK = colors.HexColor("#182B36")
GREEN = colors.HexColor("#175B54")
MUTED = colors.HexColor("#50646C")
LINE = colors.HexColor("#C9D6D5")
TINT = colors.HexColor("#EFF5F2")
LEFT, RIGHT = 49, 563
WIDTH = RIGHT - LEFT
filename = "A389150-Patel.pdf" if release else "A389150-proof.pdf"
pdf = Canvas(str(HERE / filename), pagesize=letter, invariant=not release)
pdf.setTitle("The eleven terms of OEIS A389150")
pdf.setSubject("A complete classification by descent on the largest prime factor")
pdf.setCreator("ReportLab")
if release:
    pdf.setAuthor("Dhruvik Patel")
    pdf.setCreator("OpenAI Codex and ReportLab")


def para(y, text, size=11.55, leading=16.9, color=INK, x=LEFT, width=WIDTH):
    if not has_congruence_sign:
        text = text.replace("≡", "=")  # Equality modulo the displayed modulus.
    style = ParagraphStyle("p", fontName="Vera", fontSize=size,
                           leading=leading, textColor=color)
    paragraph = Paragraph(text, style)
    _, height = paragraph.wrap(width, 790)
    paragraph.drawOn(pdf, x, y - height)
    return y - height


def put(x, y, text, font="Vera", size=10, color=INK):
    pdf.setFillColor(color)
    pdf.setFont(font, size)
    pdf.drawString(x, y, text)


def rule(y):
    pdf.setStrokeColor(LINE)
    pdf.setLineWidth(0.6)
    pdf.line(LEFT, y, RIGHT, y)


def page(n):
    put(LEFT, 754, "OEIS A389150", "VeraBold", 8.5, GREEN)
    pdf.setFont("Vera", 8.5)
    pdf.setFillColor(MUTED)
    pdf.drawRightString(RIGHT, 754, "27 November 2026")
    rule(743)
    rule(43)
    put(LEFT, 28, "The eleven terms of OEIS A389150", size=8, color=MUTED)
    pdf.drawRightString(RIGHT, 28, f"{n} / 2")


def heading(y, text):
    put(LEFT, y - 13, text, "Times-Bold", 16.5, GREEN)
    return y - 22


def factors(n):
    result = []
    p = 2
    while p <= isqrt(n):
        while n % p == 0:
            result.append(p)
            n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def verify_term(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            for e in {d, n // d}:
                if e < n and gcd(e * e - 1, n) == 1:
                    return False
    return True


def prime_tree():
    queue = [6]
    rows = []
    for m in queue:
        neighbors = (factors(m - 1), factors(m + 1))
        children = [m * fs[0] for fs in neighbors if len(fs) == 1]
        assert verify_term(m)
        queue.extend(children)
        rows.append((m, neighbors, children))
    return sorted(rows)


rows = prime_tree()
assert [m for m, _, _ in rows] == [
    6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006]
assert [m for m, _, children in rows if len(children) == 2] == [6, 30, 42, 1722]

page(1)
put(LEFT, 701, "The eleven terms of OEIS A389150", "Times-Bold", 29)
if release:
    put(LEFT, 678, "Dhruvik Patel  ·  With OpenAI Codex", "VeraBold", 11, GREEN)
y = para(660 if release else 684, "Juri-Stepan Gerasimov asked whether finitely many positive nonprimes "
         "<i>n</i> satisfy gcd(d² − 1, n) &gt; 1 for every proper positive divisor d of n.")

pdf.setFillColor(TINT)
pdf.roundRect(LEFT, y-78, WIDTH, 67, 5, stroke=0, fill=1)
put(LEFT+13, y-31, "Theorem. The complete sequence is", "VeraBold", 10.3, GREEN)
para(y-40, "1, 6, 30, 42, 870, 930, 1,722, 1,806, 863,970,<br/>"
     "2,963,562, and 2,967,006.", x=LEFT+13, width=WIDTH-26, size=11.2,
     leading=15.2)

y = heading(y-92, "The initial factors")
y = para(y, "Write P(n) for the stated divisor condition. The number 1 satisfies it "
         "vacuously. For composite n with P(n), call a prime r a witness for d if "
         "r divides n and d² ≡ 1 (mod r). Each proper divisor has a witness, and "
         "a witness cannot divide d.")
y = para(y-6, "For every prime p dividing n, use d = n/p. Its only possible witness "
         "is p, so (n/p)² ≡ 1 (mod p). This also proves that n is squarefree. "
         "If its least prime p were odd, every prime factor of p − 1 or p + 1 "
         "would be smaller than p. Thus d = p would have no witness. Hence 2 "
         "divides n, and d = 2 then forces 3 to divide n.")

y = heading(y-14, "Removing the largest prime")
y = para(y, "Let p &lt; q be primes dividing n and take t = n/(pq). A witness for t "
         "must be p or q. If p witnesses t, then t² ≡ (tq)² ≡ 1 (mod p), the "
         "second congruence coming from n/p. This gives q² ≡ 1 (mod p). If q "
         "witnesses t, the same argument gives p² ≡ 1 (mod q). Then q divides "
         "p − 1 or p + 1. Since q &gt; p, this forces q = p + 1, which again gives "
         "q² ≡ 1 (mod p).")
y = para(y-6, "Now take q largest and write n = mq. For each proper divisor d of m, "
         "dq is a proper divisor of n. Its witness r divides m, because r cannot "
         "divide dq. By the preceding result q² ≡ 1 (mod r), so (dq)² ≡ 1 "
         "(mod r) gives d² ≡ 1 (mod r). Thus P(m) holds. Since m is squarefree, "
         "the congruence for every prime factor of m gives m | q² − 1. We already "
         "have q | m² − 1 from d = m.")

if release:
    y = heading(y-13, "Related work")
    y = para(y, "In May 2025, David Radcliffe asked the corresponding question for "
             "gcd(d + 1, n) &gt; 1. The integer n = 30 distinguishes the two questions. "
             "For d = 6, gcd(7, 30) = 1 while gcd(35, 30) = 5. "
             "<link href='https://math.stackexchange.com/q/5070951' color='#175B54'>"
             "Radcliffe’s question</link> · "
             "<link href='https://oeis.org/A014117' color='#175B54'>OEIS A014117</link>",
             size=10.25, leading=14.3)
    y = para(y-4, "Ralf Steiner’s A290817 records primes of the forms p² ± p ± 1, "
             "including the branch from 41 to 1721 and 1723. Here the descent proves "
             "that every solution of the divisor condition arises from a prime neighbor. "
             "<link href='https://oeis.org/A290817' color='#175B54'>OEIS A290817</link>",
             size=10.25, leading=14.3)

assert y > 50, f"Page 1 overflow at {y}"
pdf.showPage()

page(2)
y = heading(724, "The only possible next primes")
y = para(y, "For a composite term n &gt; 6, removing its largest prime q leaves an "
         "even squarefree m divisible by 6. Since q is prime and divides m² − 1, "
         "we have m ≡ ±1 (mod q). If q &gt; m this forces q = m + 1. Equality q = m "
         "is impossible since q does not divide m. If q &lt; m, put s = (q² − 1)/m. "
         "Then 0 &lt; s &lt; q and ms ≡ −1 (mod q), so s is 1 or q − 1. The first "
         "choice gives m = q² − 1, divisible by 4 because q is odd. This contradicts "
         "squarefreeness. The second gives m = q + 1.")
y = para(y-6, "Conversely, if P(m) holds and q = m ± 1 is prime, then q is coprime "
         "to m, q² ≡ 1 (mod m), and m² ≡ 1 (mod q). A proper divisor of mq equals "
         "e or eq for some divisor e of m. If e &lt; m, its witness in m still works "
         "for e and eq. If e = m, the only proper divisor in question is m, witnessed "
         "by q. Therefore P(mq) holds.")
y = heading(y-14, "The complete enumeration")
y = para(y, "The divisors 1, 2, 3 show P(6) directly. Starting at 6, the table tests "
         "both allowed neighbors at each step. A single factor in a neighbor column "
         "is prime. The last column gives all resulting products mq.", size=9.6, leading=13.8)

xcols = [LEFT+7, LEFT+105, LEFT+239, LEFT+387]
top = y - 9
rowheight = 20.1
pdf.setFillColor(GREEN)
pdf.rect(LEFT, top-rowheight, WIDTH, rowheight, fill=1, stroke=0)
for x, label in zip(xcols, ("m", "m − 1", "m + 1", "Children mq")):
    put(x, top-12.8, label, "VeraBold", 8.6, colors.white)


def show_factors(fs):
    items = []
    for p in dict.fromkeys(fs):
        count = fs.count(p)
        assert 1 <= count <= 2
        items.append(f"{p:,}" + ("²" if count == 2 else ""))
    return " × ".join(items)


for i, (m, pair, children) in enumerate(rows):
    yrow = top - (i+1)*rowheight
    if i % 2 == 0:
        pdf.setFillColor(TINT)
        pdf.rect(LEFT, yrow-rowheight, WIDTH, rowheight, stroke=0, fill=1)
    values = [f"{m:,}", show_factors(pair[0]), show_factors(pair[1]),
              ", ".join(f"{c:,}" for c in children) or "none"]
    for x, value in zip(xcols, values):
        put(x, yrow-12.6, value, size=8.5)
y = top - 11*rowheight
rule(y)
y = para(y-11, "Every composite term descends to 6. Every child appears as a row, "
         "and every row satisfies P. Together with 1 this proves the theorem. "
         "The rows with two prime neighbors also give exactly the four twin-prime "
         "midpoints in A389150, namely <b>6, 30, 42, and 1,722.</b>", size=10.2, leading=14.8)
y = para(y-10, "Sources. J.-S. Gerasimov, sequence A389150 (25 September 2025), "
         "with R. Israel’s squarefreeness, divisibility and search observations "
         "(1 October 2025). Twin-prime midpoints are sequence A014574. "
         "<link href='https://oeis.org/A389150' color='#175B54'>OEIS A389150</link> · "
         "<link href='https://oeis.org/A014574' color='#175B54'>OEIS A014574</link>",
         size=8.2, leading=11.8, color=MUTED)

if release:
    y = heading(y-12, "Contributions and verification")
    y = para(y, "Dhruvik Patel selected the problem, directed the investigation, reviewed "
             "and checked most proof steps, and is sharing the derivation, manuscript and "
             "formalization. OpenAI Codex developed the argument, drafted the manuscript "
             "and Lean proofs, and wrote the arithmetic verifier. Lean 4.33.1 checked both "
             "theorems. The verifier independently reconstructed the tree and tested each term.",
             size=10.0, leading=13.6)
    y = para(y-4, "© 2026 Dhruvik Patel · "
             "<link href='https://creativecommons.org/licenses/by/4.0/' color='#175B54'>"
             "Creative Commons Attribution 4.0 International</link>",
             size=8.2, leading=10.2, color=MUTED)

assert y > 50, f"Page 2 overflow at {y}"
pdf.save()
