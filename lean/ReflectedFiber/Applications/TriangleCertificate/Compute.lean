module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Int.Notation

/-!
# Integer arithmetic of the triangle certificate

Everything here is computed by the kernel. No statement about real numbers is made in this file.

Numbers are integers at scale `2^64`, and `Pt` is a complex number at that scale. `visit` is the
recursion of `paper/certificate.tex`: a block of side `2^k` is replaced by its signed average as
soon as this average exceeds `8 * 2^k / 2^16`, otherwise it is split into four children. The
recursion ends at blocks of side `32`. All `1024` values of such a block are the digits, in base
`2^208`, of one integer (`cellValue`), and the sum of their absolute values is read off with five
long operations (`absSum`).

The functions `Int.mul`, `Nat.add`, ... are used in place of the notation: the kernel then has fewer
instances to unfold.
-/

@[expose] public section

namespace ReflectedFiber.TriangleCertificate

/-- A complex number at scale `2^64`. -/
structure Pt where
  /-- The real part. -/
  re : ℤ
  /-- The imaginary part. -/
  im : ℤ

/-- Division by the scale, rounded down. -/
def rdiv (a : ℤ) : ℤ := Int.ediv a 18446744073709551616

/-- The rounded product of two reals. -/
def rmul (a b : ℤ) : ℤ := rdiv (Int.mul a b)

namespace Pt

/-- The rounded product of two complex numbers. -/
def mul (x y : Pt) : Pt :=
  ⟨rdiv (Int.sub (Int.mul x.re y.re) (Int.mul x.im y.im)),
    rdiv (Int.add (Int.mul x.re y.im) (Int.mul x.im y.re))⟩

/-- The conjugate. -/
def conj (x : Pt) : Pt := ⟨x.re, Int.neg x.im⟩

/-- The number `1`. -/
def one : Pt := ⟨18446744073709551616, 0⟩

/-- Powers with nonnegative exponent. -/
def pow (x : Pt) : ℕ → Pt
  | 0 => one
  | n + 1 => mul (pow x n) x

end Pt

/-- `exp (2 π i 2^k / 2^17)` for `k = 0, ..., 15`. -/
def rots : List Pt :=
  [⟨18446744052514737556, 884279718664884⟩,
   ⟨18446743988930295427, 1768559435297740⟩,
   ⟨18446743734592527638, 3537118854339262⟩,
   ⟨18446742717241468172, 7074237578628774⟩,
   ⟨18446738647837417334, 14148474116859585⟩,
   ⟨18446722370224206390, 28296939910536374⟩,
   ⟨18446657259819241109, 56593813235639762⟩,
   ⟨18446396818965434987, 113187093788755730⟩,
   ⟨18445355067807029948, 226369926147403917⟩,
   ⟨18441188259278644697, 452705761816584062⟩,
   ⟨18424524162600791837, 905138830610008563⟩,
   ⟨18357917958986607856, 1808097102496279522⟩,
   ⟨18092295058859852118, 3598781241489102189⟩,
   ⟨17042569291174129989, 7059263338087549767⟩,
   ⟨13043817825332782212, 13043817825332782212⟩,
   ⟨0, 18446744073709551616⟩]

/-- The rotation number `k`. -/
def rot (k : ℕ) : Pt := rots.getD k Pt.one

/-- The powers `0, ..., 4`. -/
def power (x : Pt) : ℕ → Pt
  | 0 => Pt.one
  | 1 => x
  | 2 => x.mul x
  | 3 => (x.mul x).mul x
  | _ => (x.mul x).mul (x.mul x)

/-- The nine features of a phase. The numbers `0, ..., 4` are the cosines of the multiples `0, ...,
4` of the angle, the numbers `5, ..., 8` the sines of the multiples `1, ..., 4`. -/
def feat (x : Pt) (i : ℕ) : ℤ :=
  match Nat.ble i 4 with
  | true => (power x i).re
  | false => (power x (i - 4)).im

/-- The scalar product. -/
def dot : List ℤ → List ℤ → ℤ
  | c :: cs, x :: xs => Int.add (Int.mul c x) (dot cs xs)
  | _, _ => 0

/-! ### The coefficients -/

/-- Rounded powers of `q`. -/
def qpow (q : ℤ) : ℕ → ℤ
  | 0 => 18446744073709551616
  | n + 1 => rmul (qpow q n) q

/-- The multiplier of the frequencies with quadratic form `n`, zero if they are not retained. -/
def weight (q : ℤ) (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | m + 1 => match Nat.ble (m + 1) 16 with
    | true => qpow q (m + 1)
    | false => 0

/-- The frequency of a feature. -/
def freq (i : ℕ) : ℕ := match Nat.ble i 4 with
  | true => i
  | false => i - 4

/-- The matrix of the bilinear form in the features, without the block weights. -/
def entry (q : ℤ) (i j : ℕ) : ℤ :=
  match Nat.ble i 4, Nat.ble j 4 with
  | true, true => match Nat.beq (i * j) 0 with
    | true => weight q (i * i + j * j)
    | false => Int.add (weight q (i * i + j * j + i * j)) (weight q (i * i + j * j - i * j))
  | false, false => Int.sub (weight q ((i - 4) * (i - 4) + (j - 4) * (j - 4) - (i - 4) * (j - 4)))
      (weight q ((i - 4) * (i - 4) + (j - 4) * (j - 4) + (i - 4) * (j - 4)))
  | _, _ => 0

/-- The product of the first `k` halving cosines of the frequency `h`. -/
def damp (h : ℕ) : ℕ → ℤ
  | 0 => 18446744073709551616
  | k + 1 => rmul (damp h k) (power (rot k) h).re

/-- The matrix for averages over blocks of side `2^k`. -/
def coef (q : ℤ) (k i j : ℕ) : ℤ :=
  rmul (entry q i j) (rmul (damp (freq i) k) (damp (freq j) k))

/-- The product of this matrix and a vector. The matrix has two diagonal blocks. -/
def lin (q : ℤ) (k : ℕ) (X : ℕ → ℤ) (i : ℕ) : ℤ :=
  match Nat.ble i 4 with
  | true => dot ([0, 1, 2, 3, 4].map (coef q k i)) ([0, 1, 2, 3, 4].map X)
  | false => dot ([5, 6, 7, 8].map (coef q k i)) ([5, 6, 7, 8].map X)

/-! ### Blocks of side 32 in one integer -/

/-- The integer with the given digits. -/
def pack (W : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => Int.add x (Int.mul W (pack W xs))

/-- The phases of the `2^k` points of a block with center `x`, from left to right. -/
def phases : ℕ → Pt → List Pt
  | 0, x => [x]
  | k + 1, x => phases k (x.mul (rot k).conj) ++ phases k (x.mul (rot k))

/-- The base for the first coordinate. -/
def baseX : ℕ := Nat.pow 2 208

/-- The base for the second coordinate, `baseX ^ 32`. -/
def baseY : ℕ := Nat.pow baseX 32

/-- The packed feature number `i` of the offsets of the points in a block of side `32`. -/
def offsetPack (W : ℤ) (i : ℕ) : ℤ := pack W ((phases 5 Pt.one).map fun x => feat x i)

/-- The integer with `n` digits `1`. -/
def ones (W n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow W n) 1) (Nat.sub W 1)

/-- Division of all digits by the scale, rounded down. The digits have absolute value at most
`2^130`. -/
def digitDiv (W : ℕ) (V : ℤ) : ℤ :=
  let D := Int.toNat (Int.add V (Int.ofNat (Nat.mul (Nat.pow 2 130) (ones W 32))))
  Int.sub (Int.ofNat (Nat.div (Nat.sub D (Nat.land D (Nat.mul 18446744073709551615 (ones W 32))))
    18446744073709551616))
    (Int.ofNat (Nat.mul (Nat.pow 2 66) (ones W 32)))

/-- The packed feature number `i` of the 32 points in a segment with center `x`. -/
def segment (W : ℕ) (x : Pt) (i : ℕ) : ℤ :=
  match i with
  | 0 => Int.ofNat (Nat.mul 18446744073709551616 (ones W 32))
  | h + 1 => match Nat.ble (h + 1) 4 with
    | true => digitDiv W (Int.sub
        (Int.mul (feat x (h + 1)) (offsetPack (Int.ofNat W) (h + 1)))
        (Int.mul (feat x (h + 5)) (offsetPack (Int.ofNat W) (h + 5))))
    | false => digitDiv W (Int.add
        (Int.mul (feat x (h - 3)) (offsetPack (Int.ofNat W) (h + 1)))
        (Int.mul (feat x (h + 1)) (offsetPack (Int.ofNat W) (h - 3))))

/-- The integer whose digits are the `1024` values at the points of a block of side `32`. -/
def cellValue (q : ℤ) (x y : Pt) : ℤ :=
  dot ([0, 1, 2, 3, 4, 5, 6, 7, 8].map (lin q 0 (segment baseX x)))
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].map (segment baseY y))

/-- The bias `2^194` in each of the `1024` digits. -/
def bias : ℕ := Nat.mul (Nat.pow 2 194) (ones baseX 1024)

/-- The sum of the absolute values of the digits. The digits have absolute value below `2^194`. -/
def absSum (V : ℤ) : ℕ :=
  let D := Int.toNat (Int.add V (Int.ofNat bias))
  let H := Nat.land D bias
  let P := Nat.land D (Nat.sub H (Nat.div H (Nat.pow 2 194)))
  Nat.sub (Nat.add (Nat.mul 2 (Nat.mod P (Nat.sub baseX 1))) (Nat.pow 2 204))
    (Nat.mod D (Nat.sub baseX 1))

/-! ### The recursion -/

/-- The left factor of the average over a block of side `2^k`. -/
def nodeU (q : ℤ) (k : ℕ) (x : Pt) : ℤ :=
  pack (Int.ofNat baseX) ([0, 1, 2, 3, 4, 5, 6, 7, 8].map (lin q k (feat x)))

/-- The right factor. Its digits are in the opposite order. -/
def nodeV (y : Pt) : ℤ :=
  pack (Int.ofNat baseX) ([8, 7, 6, 5, 4, 3, 2, 1, 0].map (feat y))

/-- The middle digit of a product, plus `2^200`. For the factors above this is `2^192` times the
average over the block. -/
def middle (U V : ℤ) : ℕ :=
  Nat.mod (Nat.div
    (Int.toNat (Int.add (Int.mul U V) (Int.ofNat (Nat.mul (Nat.pow 2 200) (ones baseX 17)))))
    (Nat.pow baseX 8)) baseX

/-- The threshold `8 * 2^k / 2^16` at scale `2^192`. -/
def threshold (k : ℕ) : ℕ := Nat.mul (Nat.pow 2 179) (Nat.pow 2 k)

/-- `2^192` times the sum of the absolute values over the block of side `2^(n+5)` with center
`(x, y)`. -/
def visit (q : ℤ) : ℕ → Pt → Pt → ℕ
  | 0, x, y =>
    let z := middle (nodeU q 5 x) (nodeV y)
    match Nat.blt (Nat.add (Nat.pow 2 200) (threshold 5)) z with
    | true => Nat.mul (Nat.sub z (Nat.pow 2 200)) (Nat.pow 4 5)
    | false => match Nat.blt z (Nat.sub (Nat.pow 2 200) (threshold 5)) with
      | true => Nat.mul (Nat.sub (Nat.pow 2 200) z) (Nat.pow 4 5)
      | false => absSum (cellValue q x y)
  | n + 1, x, y =>
    let z := middle (nodeU q (n + 6) x) (nodeV y)
    match Nat.blt (Nat.add (Nat.pow 2 200) (threshold (n + 6))) z with
    | true => Nat.mul (Nat.sub z (Nat.pow 2 200)) (Nat.pow 4 (n + 6))
    | false => match Nat.blt z (Nat.sub (Nat.pow 2 200) (threshold (n + 6))) with
      | true => Nat.mul (Nat.sub (Nat.pow 2 200) z) (Nat.pow 4 (n + 6))
      | false =>
        let r := rot (n + 5)
        Nat.add
          (Nat.add (visit q n (x.mul r.conj) (y.mul r.conj)) (visit q n (x.mul r.conj) (y.mul r)))
          (Nat.add (visit q n (x.mul r) (y.mul r.conj)) (visit q n (x.mul r) (y.mul r)))

/-- The block number `(a, b)` of side `2^12`, for `a, b < 16`. -/
def block (q : ℤ) (a b : ℕ) : ℕ :=
  visit q 7 ((rot 12).pow (2 * a + 1)) ((rot 12).pow (2 * b + 1))

/-- A weighted sum of blocks. The entries are `(weight, a, b)`. -/
def weighted (q : ℤ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (w, a, b) :: l => Nat.add (Nat.mul w (block q a b)) (weighted q l)

/-- The multiplier `exp (-2 π² t)` at the lower end `t = 0.071266462`. -/
def qLower : ℤ := 4518338365180867975

/-- The multiplier `exp (-2 π² t)` at the upper end `t = 0.071266463`. -/
def qUpper : ℤ := 4518338275992444426

end ReflectedFiber.TriangleCertificate
