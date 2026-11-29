/-
  Erdős #128 Pure Lean 4 Certificate: Shared Pure-Lean-4 Certificate Types & Fast Kernel Primitives.
  ZERO external dependencies (pure Lean 4 `Init` only).
  All kernel-evaluated functions use plain structural recursion (no `Id.run do`/`ForIn` monad overhead)
  for maximum pure-kernel reduction speed (ZERO `native_decide`!).
-/

namespace NutzV9

/-- Exact integer SOS PSD block certificate:
    `Q_b[a][c] = ∑ v ∈ vecs, v[a] * v[c]`, PSD over `ℤ` by construction! -/
structure BlkCert where
  typeK   : Nat
  tmask   : Nat
  extra   : Nat
  wtKind  : Nat
  nFlags  : Nat
  flagMap : Array Nat
  vecs    : Array (Array Int)
  deriving Repr

/-- 7-vertex policy certificate (LO branch). -/
structure LoPolCert where
  k          : Nat
  tmask      : Nat
  cls        : Nat
  a          : Nat
  b          : Nat
  c          : Nat
  d          : Nat
  epsNum     : Nat
  needPad    : Bool
  thetaTilde : Int
  deriving Repr

/-- Exact upper-triangular edge index for undirected pairs in `0 .. n-1`,
    using standard upper-triangular edge indexing. -/
@[inline] def eidx (n u v : Nat) : Nat :=
  if u < v then u * n - (u * (u + 1)) / 2 + (v - u - 1)
  else v * n - (v * (v + 1)) / 2 + (u - v - 1)

/-- Test whether undirected edge `(u, v)` is present in bitmask `mask` on `n` vertices. -/
@[inline] def hedge (n mask u v : Nat) : Bool :=
  if u == v then false else ((mask >>> eidx n u v) &&& 1) == 1

@[inline] def hedgeI (n mask u v : Nat) : Int := if hedge n mask u v then 1 else 0
@[inline] def hedgeN (n mask u v : Nat) : Nat := if hedge n mask u v then 1 else 0

/-- Unpack canonical target index from packed `ExtWit` Nat. -/
@[inline] def unpackNextId (w : Nat) : Nat := w &&& 255

/-- Unpack permutation entry `p[i]` from packed `ExtWit` Nat (`3` bits per entry starting at bit `8`). -/
@[inline] def unpackPermAt (w i : Nat) : Nat := (w >>> (8 + 3 * i)) &&& 7

/-- Pure tail-recursive `all` over `0 .. n-1`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

/-- Pure tail-recursive fold over `0 .. n-1`. -/
def foldLt {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  let rec go : Nat → α → α
    | 0, acc => acc
    | k + 1, acc => go k (f k acc)
  go n init

/-- Apply packed permutation `w` (`new i -> old unpackPermAt w i`) to an `n`-vertex mask. -/
def permMaskPacked (n mask w : Nat) : Nat :=
  foldLt n 0 fun i acc =>
    foldLt i acc fun j acc2 =>
      if hedge n mask (unpackPermAt w j) (unpackPermAt w i) then
        acc2 ||| (1 <<< eidx n j i)
      else acc2

/-- Apply general vertex map `p : Nat → Nat` to an `n`-vertex mask. -/
def permMaskFn (n mask : Nat) (p : Nat → Nat) : Nat :=
  foldLt n 0 fun i acc =>
    foldLt i acc fun j acc2 =>
      if hedge n mask (p j) (p i) then
        acc2 ||| (1 <<< eidx n j i)
      else acc2

/-- Extend a `k`-vertex mask by vertex `k` adjacent to vertices in bitmask `att`. -/
def extendMask (k mask att : Nat) : Nat :=
  let base := foldLt k 0 fun i acc =>
    foldLt i acc fun j acc2 =>
      if hedge k mask j i then acc2 ||| (1 <<< eidx (k + 1) j i) else acc2
  foldLt k base fun i acc =>
    if ((att >>> i) &&& 1) == 1 then acc ||| (1 <<< eidx (k + 1) i k) else acc

/-- Check whether attachment bitmask `att` is an independent set in `k`-vertex graph `mask`. -/
def isIndepAtt (k mask att : Nat) : Bool :=
  allLt k fun i =>
    if ((att >>> i) &&& 1) == 1 then
      allLt i fun j =>
        if ((att >>> j) &&& 1) == 1 then !hedge k mask j i else true
    else true

/-- Check whether packed permutation `w` is a valid bijection on `0 .. n-1` (fixing `0` if `fixed0`). -/
def isValidPermPacked (n : Nat) (fixed0 : Bool) (w : Nat) : Bool :=
  (if fixed0 && n > 0 then unpackPermAt w 0 == 0 else true) &&
  allLt n fun i =>
    let pi := unpackPermAt w i
    (pi < n) && allLt i fun j => unpackPermAt w j != pi

/-- Verify an entire canonical extension table level `k -> k+1`. -/
def checkExtLevel (k : Nat) (fixed0 : Bool) (prevMasks nextMasks : Array Nat) (ext : Array (Array Nat)) : Bool :=
  (ext.size == prevMasks.size) &&
  allLt prevMasks.size fun c =>
    let bm := prevMasks[c]!
    let row := ext[c]!
    (row.size == (1 <<< k)) &&
    allLt (1 <<< k) fun att =>
      if isIndepAtt k bm att then
        let w := row[att]!
        let nid := unpackNextId w
        (nid < nextMasks.size) &&
        isValidPermPacked (k + 1) fixed0 w &&
        (permMaskPacked (k + 1) (extendMask k bm att) w == nextMasks[nid]!)
      else true

/-- Exact integer Gram matrix `Q[a][c] = ∑ v ∈ vecs, v[a] * v[c]` (PSD by definition!). -/
def mkGram (nf : Nat) (vecs : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn (n := nf) fun a =>
    Array.ofFn (n := nf) fun c =>
      vecs.foldl (fun acc v => acc + v[a.val]! * v[c.val]!) 0

end NutzV9
