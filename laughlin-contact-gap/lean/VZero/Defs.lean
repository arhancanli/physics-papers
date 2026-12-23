/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Cert
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Functions that the kernel evaluates: the matrices of the finite certificate from the short list of data. -/

namespace VZero
namespace Cert

/-- Relative degrees `D < Md`. -/
abbrev Md : ℕ := 9
/-- Powers `a < Mk`. -/
abbrev Mk : ℕ := 10
/-- `2^Ed` is the denominator of the data. -/
abbrev Ed : ℕ := 180
/-- The tail starts at `Nt`. -/
abbrev Nt : ℕ := 48

/-- One entry of the Gram matrix `G` of the squares, `c = 2^Ed G`, for the pair `F_(a,D)`, `F_(b,E)` with `b ≤ a`;
`x`, `e` are data for the tail `n ≥ Nt`. -/
structure Pt where
  c : ℤ
  a : ℕ
  D : ℕ
  b : ℕ
  E : ℕ
  x : ℕ
  e : ℕ

/-- Multiplication of a polynomial (list of coefficients) by `w + u z`; `c` is the coefficient carried over. -/
def stp (u w : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [u * c]
  | c, a :: L => (w * a + u * c) :: stp u w a L

/-- `(1 + 2z)^e`. -/
def rowQ : ℕ → List ℤ
  | 0 => [1]
  | e + 1 => stp 2 1 0 (rowQ e)
/-- `(1 - z)^d (1 + 2z)^e`. -/
def rowV (e : ℕ) : ℕ → List ℤ
  | 0 => rowQ e
  | d + 1 => stp (-1) 1 0 (rowV e d)
/-- Coefficients at even places. -/
def evn : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: _ :: L => a :: evn L
def Vr (n d : ℕ) : List ℤ := evn (rowV (n - d) d)

/-- The first `Mk` coefficients of `(4z-1)^e`. -/
def czQ : ℕ → List ℤ
  | 0 => [1]
  | e + 1 => (stp 4 (-1) 0 (czQ e)).take Mk
/-- The first `Mk` coefficients of `(z+2)^b (4z-1)^e`. -/
def czL (e : ℕ) : ℕ → List ℤ
  | 0 => czQ e
  | b + 1 => (stp 1 2 0 (czL e b)).take Mk

/-- Coefficient of the four-body term of `p` at total degree `n`. -/
def kco (n : ℕ) (p : Pt) : ℤ :=
  p.c * ((p.a.factorial * 2 ^ p.a * 3 ^ p.D * n.descFactorial p.E * 12 ^ p.E : ℕ) : ℤ) * (czL (n - p.E) p.b).getD p.a 0

abbrev Tm := ℤ × List ℤ × List ℤ

def grp (P : List Pt) (n D E : ℕ) : ℤ := (P.map fun p => cond (Nat.beq p.D D && Nat.beq p.E E) (kco n p) 0).sum

/-- Coordinate vector. -/
def unit (i : ℕ) : List ℤ := List.replicate i 0 ++ [1]

/-- The four-body terms at total degree `n`, in terms of a representation `V d` of the vectors `v_(d,n-d)`. -/
def TK (P : List Pt) (V : ℕ → List ℤ) (n : ℕ) : List Tm :=
  (List.range Md).flatMap fun D => (List.range Md).map fun E =>
    if D ≤ n ∧ E ≤ n then (-(10 ^ (n + 2) * grp P n D E), V D, V E) else (0, [], [])
/-- The price terms, `d < m`. -/
def TB (Bc : ℕ) (V : ℕ → List ℤ) (n m : ℕ) : List Tm :=
  (List.range m).map fun d => (((Bc * 27 ^ n * (n.descFactorial d / d.factorial) * 2 ^ d : ℕ) : ℤ), V d, V d)
/-- The quadratic form at total degree `n` (times `n! 36^n 9^n 2^Ed 10^(n+2)`), all terms, in the exchange-symmetric basis. -/
def Tn (P : List Pt) (th Bc : ℕ) (V : ℕ → List ℤ) (n mu : ℕ) : List Tm :=
  (((th * 9 ^ n * 10 ^ (n + 2) : ℕ) : ℤ), [1], [1]) :: ((mu : ℤ), V 1, V 1) :: (TB Bc V n (n + 1) ++ TK P V n)
/-- The rows `Vr n d`, `d ≤ n`, from a table. -/
def tab (T : List (List ℤ)) (d : ℕ) : List ℤ := T.getD d []
/-- The table is right (row 1 is only used with coefficient 0 for `n = 0`). -/
def okV (T : List (List ℤ)) (n : ℕ) : Bool := decide (T = (List.range (n + 1)).map (Vr n))
/-- The form for larger `n` in the vectors `v_(d,n-d)`, `d < Md`, without the contact term (times `n! 36^n 2^Ed 10^(n+2)`). -/
def Un (P : List Pt) (Bc : ℕ) (n : ℕ) : List Tm := TB Bc unit n Md ++ TK P unit n

/-- Twice the symmetric matrix of a list of terms `c (v·x)(w·x)`. -/
def matS : List Tm → List (List ℤ)
  | [] => []
  | t :: T => subOuter (-t.1) t.2.2 (subOuter (-t.1) t.2.1 (matS T) t.2.2) t.2.1

/-- One block of the squares, `D - a = t`: the entry of `Φ`, entries between `Φ` and `F_(D,D)`, the other entries, and `L` with
`G = L^T L`. -/
structure Blk where
  t : ℤ
  cT : ℤ
  Q : List (ℤ × ℕ)
  P : List Pt
  L : List (List ℤ)

/-- The form of the squares of a block in the variables `F_(a,a+t)` (place `a`) and `Φ` (place `Mk`). -/
def T0 (b : Blk) : List Tm :=
  (b.cT, unit Mk, unit Mk) :: ((b.Q.map fun q => (q.1, unit Mk, unit q.2)) ++ b.P.map fun p => (p.c, unit p.a, unit p.b))
def okB (b : Blk) : Bool :=
  check (Mk + 1) (matS (T0 b)) b.L 1 && (b.P.all fun p => decide ((p.D : ℤ) = p.a + b.t) && decide ((p.E : ℤ) = p.b + b.t))
    && (b.Q.all fun q => decide (b.t = 0) && decide (q.2 < Mk) && decide (q.2 < Md))
def allP (B : List Blk) : List Pt := B.flatMap fun b => b.P
def allQ (B : List Blk) : List (ℤ × ℕ) := B.flatMap fun b => b.Q
def allT (B : List Blk) : ℤ := (B.map fun b => b.cT).sum

/-- Coefficient of the weight of relative degree `D`. -/
def cS (Q : List (ℤ × ℕ)) (P : List Pt) (D : ℕ) : ℤ :=
  (Q.map fun q => if q.2 = D then q.1 else 0).sum
    + (P.map fun p => if p.a = p.b ∧ p.D = D then p.c * ((p.a.factorial * 6 ^ p.a : ℕ) : ℤ) else 0).sum
def rowS (An : ℕ) (Q : List (ℤ × ℕ)) (P : List Pt) (D : ℕ) : Bool :=
  decide (cS Q P D * ((D.factorial * 6 ^ D * 10 ^ (D + 1) : ℕ) : ℤ)
    ≤ (if D % 2 = 0 then 1 else -1) * ((2 ^ (Ed + 1 - D) * 10 ^ (D + 1) : ℕ) : ℤ) + ((An * 2 ^ (Ed - 20) * 9 ^ D : ℕ) : ℤ))

/-- Conditions on one entry: order, equal difference of the degrees, range, and the bound for the tail at `n = Nt`. -/
def okP (p : Pt) : Bool :=
  decide (p.b ≤ p.a) && decide (p.D + p.b = p.E + p.a) && decide (p.a < Mk) && decide (p.D < Md) && decide (4 ≤ p.x) &&
  decide ((p.c.natAbs * (p.a.factorial * 6 ^ p.a)) ^ 2 * (p.D.factorial * 6 ^ p.D * (p.E.factorial * 6 ^ p.E))
      * (p.x ^ p.a * (1 + 2 * p.x) ^ p.b * (4 + p.x) ^ (Nt - p.E) * 10 ^ Nt) ^ 2
    ≤ (p.e * 9 ^ Nt * (3 * p.x) ^ (p.b + (Nt - p.E))) ^ 2)

end Cert
end VZero
