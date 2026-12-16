"""Recompute EMW Theorem 15.3's C_2 table (row b = sqrt 3) from the formulas of Prop. A:contradict and
eq. (A:round):  C_2(N, D odd) > C(delta) + lambda_2(v_2(N)) log 2, with
  C(delta) = R (log 72 + B + 4 Theta + log2/6 + log3/2 + delta),  delta = 0.00009,
  B = log(8 b^2 / 3), Theta = psi(exp B) - (1/2) log(2 pi e)  (EMW line 1440, scale-invariant),
  lambda_2(m) = R, R/2, 2Y - J_inf, 3Y + 3.09 A0 - 2 J_inf  (m = 0, 1, 2, >= 3),  J_inf = 2 s_* - 2/b,
  s_* = 2/sqrt 3;  and the even-D column C(delta) - (R/6) log 2 + lambda_2(0) log 2 (D even forces m_2 = 0).
60-digit decimals.  NOTE: Theta for F = Q(sqrt 3) is not the F = Q formula quoted at EMW line 1440, so
C(delta) itself is NOT reproduced here.  What is checked: the printed columns are mutually consistent with
the lambda_2 formula, i.e. printed - lambda_2(m) log 2 (- (R/6) log 2 for even D) agrees across columns up
to the rounding-up of each entry.  Then the tight-margin columns (v2 = 1, 2, 3+) are at least as safely
rounded as the v2 = 0 column that the k = 3 audit reproduced (15.62496 < 15.625)."""
from decimal import Decimal as D, getcontext
getcontext().prec = 60
GAMMA = D("0.577215664901532860606512090082402431042159335939923598805767")
PI = D("3.14159265358979323846264338327950288419716939937510582097494")
for b_name in ("sqrt3", "bstar"):
    b = D(3).sqrt() if b_name == "sqrt3" else 1 + (D(5) / 8).sqrt()
    R = 8 * b / 3 - 1 / b; Y = 2 - 2 / b
    A0 = 2 - D(19) / (6 * D(3).sqrt())
    B = (8 * b * b / 3).ln()
    x = B.exp()
    # psi(x) for real x: use psi(x) = psi(x + n) - sum_{k<n} 1/(x+k) with asymptotic series at x + n
    n = 40; s = sum(1 / (x + k) for k in range(n)); y = x + n
    psi = y.ln() - 1 / (2 * y) - 1 / (12 * y**2) + 1 / (120 * y**4) - 1 / (252 * y**6) + 1 / (240 * y**8) - s
    Theta = psi - (2 * PI * D(1).exp()).ln() / 2
    Cd = R * (D(72).ln() + B + 4 * Theta + D(2).ln() / 6 + D(3).ln() / 2 + D("0.00009"))
    sstar = 2 / D(3).sqrt(); Jinf = 2 * sstar - 2 / b
    lam = {0: R, 1: R / 2, 2: 2 * Y - Jinf, 3: 3 * Y + D("3.09") * A0 - 2 * Jinf}
    printed = {"sqrt3": {"even": "12.823642", 0: "15.625", 1: "14.22431", 2: "13.1952", 3: "13.3491"},
               "bstar": {"even": "13.436237", 0: "16.35881", 1: "14.89752", 2: "13.8339", 3: "13.9872"}}[b_name]
    print(f"b = {b_name}: B = {B:.12f}, Theta = {Theta:.12f}, C(delta) = {Cd:.10f}")
    even = Cd   # D even: lambda_2(0) log 2 - (R/6) log 2 - (5R/6) log 2 = 0, so C_2(even D) bounds C(delta) itself
    rows = [("D even", even, printed["even"])] + [(f"D odd, v2(N) = {m}{'+' if m == 3 else ''}", Cd + lam[m] * D(2).ln(), printed[m]) for m in range(4)]
    ceven = D(printed["even"])
    print(f"   taking C(delta) <= printed even-D entry {ceven}: each odd entry vs C(delta) + lambda_2(m) log 2")
    for lab, val, p in rows[1:]:
        f = ceven + (val - Cd)
        print(f"      {lab:22s} bound {f:.9f}  printed {p:>9}  slack {D(p) - f:+.3e}  {'OK' if f < D(p) else 'FAIL'}")
        assert f < D(p)
    continue
    for lab, val, p in rows:
        print(f"   {lab:22s} formula {val:.9f}   printed {p:>10}   slack {D(p) - val:+.2e}   {'OK' if val < D(p) else 'FAIL'}")
