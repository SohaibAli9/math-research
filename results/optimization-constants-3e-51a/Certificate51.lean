import Init

/- Arithmetic part of the 51a proof. Coefficients in ascending degree.
   No Mathlib, external certificate data, native evaluation or axioms. -/
namespace Certificate51
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def D : Int := 10^24
def U : Int := -191205709389592268177816
def V : Int := -204897430980860118477991
def C : Int := 1709171425067672191218090
def Z : Int := 638040014212835629403213
def B : Int := 58507881967451359318

theorem parameters :
    0 < U^2 + V^2 ∧ 1000^2 * (U^2 + V^2) < 281^2 * D^2 ∧
    0 < Z ∧ Z < D ∧ 0 < C ∧
    (C+1)*B ≤ D*10^20 ∧
    2 * D * 281^55 < 1000^44 * (1000^11 - 281^11) := by decide +kernel

abbrev Poly := List Int
def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => (x+y)::add xs ys

def scale (c : Int) (p : Poly) : Poly := p.map (fun x => c*x)
def mul : Poly → Poly → Poly
  | [], _ => []
  | x::xs, p => add (scale x p) (0::mul xs p)

def cheb : Nat → Poly
  | 0 => [1]
  | 1 => [-3,4]
  | n+2 => add (mul [-2,4] (cheb (n+1))) (scale (-1) (cheb n))

def gaussian : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (a,b) := gaussian n
    (U*a-V*b,V*a+U*b)

-- D^45 times the real or imaginary part of the truncated sum without 2 cos θ.
def part (im : Bool) : Poly :=
  (List.range 10).foldl (fun acc n =>
    let k := n*(n+1)/2
    let pair := gaussian k
    add acc (scale ((if im then pair.2 else pair.1)*D^(45-k)) (cheb n))) []

-- D^109 times (C/D)^2 - Q(y/D).
def gap : Poly :=
  let a := part false
  let b := part true
  let sq := add (mul a a) (mul b b)
  (C^2 * D^107) :: (sq.zipIdx.map fun (c,i) => -4*c*D^(18-i))

-- p(y) = r + (y-z) q(y).
def divide (z : Int) (p : Poly) : Int × Poly :=
  match p.reverse with
  | [] => (0,[])
  | c::cs => cs.foldl (fun (r,q) a => (a+z*r,r::q)) (c,[])

def test : Bool :=
  let (a,p) := divide Z gap
  let (b,q) := divide Z p
  let (c,t) := divide D q
  let h := scale (-1) t
  let rest := h.drop 1
  let bound := rest.foldr (fun x y => (x.natAbs : Int)+D*y) 0
  gap.length == 20 && h.length == 17 &&
    decide (a > D*b.natAbs) && decide (c > 0) &&
    decide (h.headD 0 > D*bound)

theorem arithmetic_certificate : test = true := by decide +kernel
#print axioms arithmetic_certificate
#print axioms parameters
end Certificate51
