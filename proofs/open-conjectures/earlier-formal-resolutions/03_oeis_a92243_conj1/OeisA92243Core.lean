/-
OeisA92243Core.lean — Pure-kernel Bézout Batch Primality & Tug-of-War Prime-Gap Walk Engine.
Zero `sorry`, zero `native_decide`, strictly standard Lean axioms.
-/
module

public import FormalConjecturesUtil

@[expose] public section

namespace OeisA92243Core

/-- Local exact copy of `OeisA92243.primeGap` (definitionally equal to upstream `92243.lean`). -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Local exact copy of `OeisA92243.a` (definitionally equal to upstream `92243.lean`). -/
noncomputable def tugScore (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

/-- Inductive invariant along the verified prime sequence. -/
def PrimeWalkOk (idx p prevGap : ℕ) (score : ℤ) : Prop :=
  1 ≤ idx ∧
  Nat.nth Nat.Prime idx = p ∧
  primeGap idx = prevGap ∧
  tugScore idx = score

/-- Sign delta helper matching `((g : ℤ) - (prevGap : ℤ)).sign`. -/
def signDiff (g prevGap : ℕ) : ℤ :=
  if g > prevGap then 1 else if g < prevGap then -1 else 0

theorem signDiff_eq (g prevGap : ℕ) :
    signDiff g prevGap = ((g : ℤ) - (prevGap : ℤ)).sign := by
  unfold signDiff
  by_cases h1 : g > prevGap
  · rw [if_pos h1]
    have hpos : (0 : ℤ) < (g : ℤ) - (prevGap : ℤ) := by omega
    exact (Int.sign_eq_one_of_pos hpos).symm
  · rw [if_neg h1]
    by_cases h2 : g < prevGap
    · rw [if_pos h2]
      have hneg : (g : ℤ) - (prevGap : ℤ) < 0 := by omega
      exact (Int.sign_eq_neg_one_of_neg hneg).symm
    · rw [if_neg h2]
      have heq : (g : ℤ) - (prevGap : ℤ) = 0 := by omega
      rw [heq]; rfl

/-- Advancing `Nat.nth Nat.Prime` by 1 given a prime `p + g` with no primes strictly between `p` and `p + g`. -/
theorem nth_prime_succ_of_gap {idx p g : ℕ}
    (hcur : Nat.nth Nat.Prime idx = p)
    (hg : 0 < g)
    (hp_next : Nat.Prime (p + g))
    (hnone : ∀ m, p < m → m < p + g → ¬ Nat.Prime m) :
    Nat.nth Nat.Prime (idx + 1) = p + g := by
  have hinf := Nat.infinite_setOf_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  set q := Nat.nth Nat.Prime (idx + 1)
  have hq_prime : Nat.Prime q := Nat.nth_mem_of_infinite hinf (idx + 1)
  have hp_lt_q : p < q := by
    rw [← hcur]; exact hmono (Nat.lt_succ_self idx)
  have hq_le : q ≤ p + g := by
    by_contra hgt
    push_neg at hgt
    have hk_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime (p + g)) = p + g :=
      Nat.nth_count hp_next
    set k := Nat.count Nat.Prime (p + g)
    have hidx_lt_k : idx < k := by
      by_contra hle
      push_neg at hle
      have : p + g ≤ p := by
        rw [← hk_eq, ← hcur]; exact hmono.monotone hle
      omega
    have hsucc_le_k : idx + 1 ≤ k := hidx_lt_k
    have : q ≤ p + g := by
      rw [← hk_eq]; exact hmono.monotone hsucc_le_k
    omega
  by_contra hne
  have hq_lt : q < p + g := lt_of_le_of_ne hq_le hne
  exact hnone q hp_lt_q hq_lt hq_prime

/-- Single verified step of `PrimeWalkOk`. -/
theorem primeWalkOk_step {idx p prevGap g : ℕ} {score : ℤ}
    (hcur : PrimeWalkOk idx p prevGap score)
    (hg : 0 < g)
    (hp_next : Nat.Prime (p + g))
    (hnone : ∀ m, p < m → m < p + g → ¬ Nat.Prime m) :
    PrimeWalkOk (idx + 1) (p + g) g (score + signDiff g prevGap) := by
  rcases hcur with ⟨hidx1, hnth, hgap, hscore⟩
  have hnth_next : Nat.nth Nat.Prime (idx + 1) = p + g :=
    nth_prime_succ_of_gap hnth hg hp_next hnone
  have hgap_next : primeGap (idx + 1) = g := by
    unfold primeGap
    simp only [Nat.add_sub_cancel, hnth_next, hnth]
    omega
  have hscore_next : tugScore (idx + 1) = score + signDiff g prevGap := by
    unfold tugScore
    have hnot1 : ¬ (idx + 1 ≤ 1) := by omega
    rw [if_neg hnot1]
    have hIcc : Finset.Icc 2 (idx + 1) = insert (idx + 1) (Finset.Icc 2 idx) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : idx + 1 ∉ Finset.Icc 2 idx := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    have hprev_sum : ∑ k ∈ Finset.Icc 2 idx, ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign = score := by
      by_cases h1 : idx = 1
      · subst h1
        have hsc0 : score = 0 := by
          rw [← hscore]; unfold tugScore; simp
        rw [hsc0]
        have hempty : Finset.Icc 2 1 = ∅ := by decide
        rw [hempty, Finset.sum_empty]
      · rw [← hscore]; unfold tugScore; rw [if_neg (by omega)]
    rw [hprev_sum, Nat.add_sub_cancel, hgap_next, hgap, signDiff_eq]
  exact ⟨by omega, hnth_next, hgap_next, hscore_next⟩

/-- Base state at `idx = 1` (`p_1 = 3`, `gap = 1`, `tugScore 1 = 0`). -/
theorem primeWalkOk_one : PrimeWalkOk 1 3 1 0 := by
  refine ⟨le_refl 1, Nat.nth_prime_one_eq_three, ?_, ?_⟩
  · unfold primeGap
    rw [Nat.nth_prime_one_eq_three, show (1 - 1 : ℕ) = 0 from rfl, Nat.nth_prime_zero_eq_two]
  · unfold tugScore; simp

/-- Primality predicate exact for all `m ≤ 1933` (`43 < √1933 < 44`). -/
def isPrimeLe1933 (m : ℕ) : Bool :=
  if m ≤ 43 then
    m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 ||
    m == 19 || m == 23 || m == 29 || m == 31 || m == 37 || m == 41 || m == 43
  else
    !(m % 2 == 0 || m % 3 == 0 || m % 5 == 0 || m % 7 == 0 || m % 11 == 0 ||
      m % 13 == 0 || m % 17 == 0 || m % 19 == 0 || m % 23 == 0 || m % 29 == 0 ||
      m % 31 == 0 || m % 37 == 0 || m % 41 == 0 || m % 43 == 0)

private theorem isPrimeLe1933_small (m : ℕ) (hm : m ≤ 43) :
    isPrimeLe1933 m = true ↔ Nat.Prime m := by
  interval_cases m <;> decide

private theorem small_prime_le_43 {d : ℕ} (hd : Nat.Prime d) (hle : d ≤ 43) :
    d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨
    d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31 ∨ d = 37 ∨ d = 41 ∨ d = 43 := by
  interval_cases d <;> first | exact absurd hd (by decide) | simp

theorem isPrimeLe1933_iff {m : ℕ} (hm : m ≤ 1933) :
    isPrimeLe1933 m = true ↔ Nat.Prime m := by
  by_cases h43 : m ≤ 43
  · exact isPrimeLe1933_small m h43
  · unfold isPrimeLe1933
    rw [if_neg h43]
    constructor
    · intro h
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, h31⟩, h37⟩, h41⟩, h43'⟩
      by_contra hnp
      have hm1 : m ≠ 1 := by omega
      have hd_prime : Nat.Prime m.minFac := Nat.minFac_prime hm1
      have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hd_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hd_le : m.minFac ≤ 43 := by nlinarith
      have hmod0 : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
      rcases small_prime_le_43 hd_prime hd_le with
        hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
        rw [hd] at hmod0
      · exact h2 hmod0
      · exact h3 hmod0
      · exact h5 hmod0
      · exact h7 hmod0
      · exact h11 hmod0
      · exact h13 hmod0
      · exact h17 hmod0
      · exact h19 hmod0
      · exact h23 hmod0
      · exact h29 hmod0
      · exact h31 hmod0
      · exact h37 hmod0
      · exact h41 hmod0
      · exact h43' hmod0
    · intro hp
      have hndvd : ∀ q : ℕ, Nat.Prime q → q ≤ 43 → m % q ≠ 0 := by
        intro q hq hqle hmod
        have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
        · exact hq.ne_one h1
        · omega
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
        hndvd 2 (by decide) (by omega),
        hndvd 3 (by decide) (by omega)⟩,
        hndvd 5 (by decide) (by omega)⟩,
        hndvd 7 (by decide) (by omega)⟩,
        hndvd 11 (by decide) (by omega)⟩,
        hndvd 13 (by decide) (by omega)⟩,
        hndvd 17 (by decide) (by omega)⟩,
        hndvd 19 (by decide) (by omega)⟩,
        hndvd 23 (by decide) (by omega)⟩,
        hndvd 29 (by decide) (by omega)⟩,
        hndvd 31 (by decide) (by omega)⟩,
        hndvd 37 (by decide) (by omega)⟩,
        hndvd 41 (by decide) (by omega)⟩,
        hndvd 43 (by decide) (by omega)⟩

/-- Check all integers in `[cur, hi)` are non-prime under `isPrimeLe1933`. -/
def checkSmallComps : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, cur, hi =>
    if cur >= hi then true
    else if isPrimeLe1933 cur then false
    else checkSmallComps fuel (cur + 1) hi

theorem checkSmallComps_sound : ∀ fuel cur hi,
    checkSmallComps fuel cur hi = true → hi ≤ 1933 →
    ∀ m, cur ≤ m → m < hi → ¬ Nat.Prime m
  | 0, _, _, h, _ => by simp [checkSmallComps] at h
  | fuel + 1, cur, hi, h, hhi => by
    unfold checkSmallComps at h
    by_cases hge : cur ≥ hi
    · intro m hm1 hm2; omega
    · rw [if_neg hge] at h
      by_cases hpr : isPrimeLe1933 cur = true
      · rw [if_pos hpr] at h; simp at h
      · rw [if_neg hpr] at h
        intro m hm1 hm2
        by_cases heq : m = cur
        · subst heq
          intro hp
          exact hpr ((isPrimeLe1933_iff (by omega)).mpr hp)
        · exact checkSmallComps_sound fuel (cur + 1) hi h hhi m (by omega) hm2

/-- Walk small primes `≤ 1933`, simultaneously proving `PrimeWalkOk` and divisibility of `pProd`. -/
def walkSmall (gaps : List ℕ) (idx p prevGap : ℕ) (score : ℤ) (pProd : ℕ) :
    Option (ℕ × ℕ × ℕ × ℤ × ℕ) :=
  match gaps with
  | [] => some (idx, p, prevGap, score, pProd)
  | g :: rest =>
    if g == 0 then none
    else
      let pNext := p + g
      if pNext ≤ 1933 && isPrimeLe1933 pNext && checkSmallComps 40 (p + 1) pNext then
        walkSmall rest (idx + 1) pNext g (score + signDiff g prevGap) (pProd * pNext)
      else none

theorem walkSmall_sound : ∀ gaps idx p prevGap score pProd idxEnd pEnd gEnd scoreEnd prodEnd,
    walkSmall gaps idx p prevGap score pProd = some (idxEnd, pEnd, gEnd, scoreEnd, prodEnd) →
    PrimeWalkOk idx p prevGap score →
    (∀ d ≤ p, Nat.Prime d → d ∣ pProd) →
    PrimeWalkOk idxEnd pEnd gEnd scoreEnd ∧ (∀ d ≤ pEnd, Nat.Prime d → d ∣ prodEnd)
  | [], idx, p, prevGap, score, pProd, idxEnd, pEnd, gEnd, scoreEnd, prodEnd, h, hok, hdiv => by
    simp only [walkSmall, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hok, hdiv⟩
  | g :: rest, idx, p, prevGap, score, pProd, idxEnd, pEnd, gEnd, scoreEnd, prodEnd, h, hok, hdiv => by
    unfold walkSmall at h
    by_cases hg0 : (g == 0) = true
    · rw [if_pos hg0] at h; simp at h
    · rw [if_neg hg0] at h
      dsimp only at h
      by_cases hcond : ((p + g ≤ 1933) && isPrimeLe1933 (p + g) && checkSmallComps 40 (p + 1) (p + g)) = true
      · rw [if_pos hcond] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hle, hpr⟩, hcomps⟩
        have hg_pos : 0 < g := by
          simp only [beq_iff_eq] at hg0; omega
        have hp_next : Nat.Prime (p + g) := (isPrimeLe1933_iff hle).mp hpr
        have hnone : ∀ m, p < m → m < p + g → ¬ Nat.Prime m := by
          intro m hm1 hm2
          exact checkSmallComps_sound 40 (p + 1) (p + g) hcomps hle m (by omega) hm2
        have hok' := primeWalkOk_step hok hg_pos hp_next hnone
        have hdiv' : ∀ d ≤ p + g, Nat.Prime d → d ∣ pProd * (p + g) := by
          intro d hd hdp
          by_cases hdle : d ≤ p
          · exact dvd_mul_of_dvd_left (hdiv d hdle hdp) (p + g)
          · by_cases hdeq : d = p + g
            · subst hdeq; exact dvd_mul_left (p + g) pProd
            · exact absurd hdp (hnone d (by omega) (by omega))
        exact walkSmall_sound rest (idx + 1) (p + g) g (score + signDiff g prevGap) (pProd * (p + g))
          idxEnd pEnd gEnd scoreEnd prodEnd h hok' hdiv'
      · rw [if_neg hcond] at h; simp at h

def P_small : ℕ := 1232884686356031041377770274909023003025799307731255140370738413308152985476108325726986893754930196270376652446396096945374572461584688364788954943733306106924190517745295741817654404067578427718593629323002794368887081024194679246134792552797265178897047238166257895015581405215419567440003634099665426782747562754271025651061568517757494031698114759313452369563315813809403843614760521825834530259576823460164804951947823270773001245107033489208047191903290664945827423823731608059890138414948156491685493401866838456491856286179799000675021847327262204887796366357247941015140384630143165197154164162031514406614951964419071320845387120755644265047316731158237415579301849046536572865127252313996586366826497102907184932625267714927016516963160055830423219892010286811004769731651743084123476415403043479900592630

private def smallGaps0 : List ℕ := [2, 2, 4, 2, 4, 2, 4, 6, 2, 6, 4, 2, 4, 6, 6, 2, 6, 4, 2, 6, 4, 6, 8, 4, 2, 4, 2, 4, 14, 4, 6, 2, 10, 2, 6, 6, 4, 6, 6, 2, 10, 2, 4, 2, 12, 12, 4, 2, 4, 6, 2, 10, 6, 6, 6, 2, 6, 4, 2, 10, 14, 4, 2, 4, 14, 6, 10, 2, 4, 6, 8, 6, 6, 4]
private def smallGaps1 : List ℕ := [6, 8, 4, 8, 10, 2, 10, 2, 6, 4, 6, 8, 4, 2, 4, 12, 8, 4, 8, 4, 6, 12, 2, 18, 6, 10, 6, 6, 2, 6, 10, 6, 6, 2, 6, 6, 4, 2, 12, 10, 2, 4, 6, 6, 2, 12, 4, 6, 8, 10, 8, 10, 8, 6, 6, 4, 8, 6, 4, 8, 4, 14, 10, 12, 2, 10, 2, 4, 2, 10, 14, 4, 2, 4, 14]
private def smallGaps2 : List ℕ := [4, 2, 4, 20, 4, 8, 10, 8, 4, 6, 6, 14, 4, 6, 6, 8, 6, 12, 4, 6, 2, 10, 2, 6, 10, 2, 10, 2, 6, 18, 4, 2, 4, 6, 6, 8, 6, 6, 22, 2, 10, 8, 10, 6, 6, 8, 12, 4, 6, 6, 2, 6, 12, 10, 18, 2, 4, 6, 2, 6, 4, 2, 4, 12, 2, 6, 34, 6, 6, 8, 18, 10]
private def smallGaps3 : List ℕ := [14, 4, 2, 4, 6, 8, 4, 2, 6, 12, 10, 2, 4, 2, 4, 6, 12, 12, 8, 12, 6, 4, 6, 8, 4, 8, 4, 14, 4, 6, 2, 4, 6, 2, 6, 10, 20, 6, 4, 2, 24, 4, 2, 10, 12, 2, 10, 8, 6, 6, 6, 18, 6, 4, 2, 12, 10, 12, 8, 16, 14, 6, 4, 2, 4, 2, 10, 12, 6, 6, 18, 2]

set_option maxRecDepth 8192 in
private theorem small_walk_0 :
    walkSmall smallGaps0 1 3 1 (0 : ℤ) 6 =
      some (75, 383, 4, (2 : ℤ), 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130) := rfl

set_option maxRecDepth 8192 in
private theorem small_walk_1 :
    walkSmall smallGaps1 75 383 4 (2 : ℤ) 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 =
      some (150, 877, 14, (4 : ℤ), 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110) := rfl

set_option maxRecDepth 8192 in
private theorem small_walk_2 :
    walkSmall smallGaps2 150 877 14 (4 : ℤ) 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110 =
      some (222, 1409, 10, (13 : ℤ), 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330) := rfl

set_option maxRecDepth 8192 in
private theorem small_walk_3 :
    walkSmall smallGaps3 222 1409 10 (13 : ℤ) 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330 =
      some (294, 1933, 2, (11 : ℤ), P_small) := rfl

/-- Verified base theorem at `idx = 294` (`p_294 = 1933`, `a 294 = 11`) plus full divisibility of `P_small`. -/
theorem base_294 :
    PrimeWalkOk 294 1933 2 11 ∧ (∀ d ≤ 1933, Nat.Prime d → d ∣ P_small) := by
  have hdiv1 : ∀ d ≤ 3, Nat.Prime d → d ∣ 6 := by
    intro d hd hdp
    interval_cases d <;> first | exact absurd hdp (by decide) | decide
  have h0 := walkSmall_sound smallGaps0 1 3 1 (0 : ℤ) 6
    75 383 4 (2 : ℤ) 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 small_walk_0 primeWalkOk_one hdiv1
  have h1 := walkSmall_sound smallGaps1 75 383 4 (2 : ℤ) 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130
    150 877 14 (4 : ℤ) 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110 small_walk_1 h0.1 h0.2
  have h2 := walkSmall_sound smallGaps2 150 877 14 (4 : ℤ) 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110
    222 1409 10 (13 : ℤ) 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330 small_walk_2 h1.1 h1.2
  have h3 := walkSmall_sound smallGaps3 222 1409 10 (13 : ℤ) 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330
    294 1933 2 (11 : ℤ) P_small small_walk_3 h2.1 h2.2
  exact h3

theorem prime_of_coprime_Psmall {m : ℕ} (hlo : 1933 < m) (hhi : m ≤ 3736489)
    (hcop : Nat.Coprime m P_small) : Nat.Prime m := by
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hd_prime : Nat.Prime m.minFac := Nat.minFac_prime hm1
  have hd_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hd_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : m.minFac ≤ 1933 := by nlinarith
  have hd_dvd_P : m.minFac ∣ P_small := base_294.2 m.minFac hd_le hd_prime
  have hd_dvd_1 : m.minFac ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hd_dvd_m hd_dvd_P
  exact hd_prime.ne_one (Nat.eq_one_of_dvd_one hd_dvd_1)

theorem coprime_of_bezout {Q P u v : ℕ} (h : u * Q = v * P + 1) : Nat.Coprime Q P := by
  rw [Nat.Coprime]
  apply Nat.eq_one_of_dvd_one
  have h1 : Nat.gcd Q P ∣ u * Q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left Q P) u
  have h2 : Nat.gcd Q P ∣ v * P := dvd_mul_of_dvd_right (Nat.gcd_dvd_right Q P) v
  rw [h] at h1
  exact (Nat.dvd_add_right h2).mp h1

/-- Wheel-15015 + witness divisor check for odd integers in `[cur, hi)`. -/
def checkOddComps : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, cur, hi, ws =>
    if cur >= hi then some ws
    else if cur % 3 == 0 || cur % 5 == 0 || cur % 7 == 0 || cur % 11 == 0 || cur % 13 == 0 then
      checkOddComps fuel (cur + 2) hi ws
    else
      match ws with
      | [] => none
      | d :: rest =>
        if 1 < d && d < cur && cur % d == 0 then
          checkOddComps fuel (cur + 2) hi rest
        else none

private theorem not_prime_of_mod_zero {m d : ℕ} (hd1 : 1 < d) (hdm : d < m) (hmod : m % d = 0) :
    ¬ Nat.Prime m := by
  intro hp
  have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

theorem checkOddComps_sound : ∀ fuel cur hi ws rest,
    checkOddComps fuel cur hi ws = some rest →
    13 < cur → cur % 2 = 1 →
    ∀ m, cur ≤ m → m < hi → m % 2 = 1 → ¬ Nat.Prime m
  | 0, _, _, _, _, h, _, _ => by simp [checkOddComps] at h
  | fuel + 1, cur, hi, ws, rest, h, h13, hodd => by
    unfold checkOddComps at h
    split_ifs at h with hge hwheel
    · intro m hm1 hm2 _; omega
    · intro m hm1 hm2 hmodd
      by_cases heq : m = cur
      · subst heq
        simp only [Bool.or_eq_true, beq_iff_eq] at hwheel
        rcases hwheel with (((h3 | h5) | h7) | h11) | h13'
        · exact not_prime_of_mod_zero (by omega) (by omega) h3
        · exact not_prime_of_mod_zero (by omega) (by omega) h5
        · exact not_prime_of_mod_zero (by omega) (by omega) h7
        · exact not_prime_of_mod_zero (by omega) (by omega) h11
        · exact not_prime_of_mod_zero (by omega) (by omega) h13'
      · exact checkOddComps_sound fuel (cur + 2) hi ws rest h (by omega) (by omega) m (by omega) hm2 hmodd
    · cases ws with
      | nil => simp at h
      | cons d ws' =>
        simp only at h
        by_cases hdok : (1 < d && d < cur && cur % d == 0) = true
        · rw [if_pos hdok] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdok
          rcases hdok with ⟨⟨hd1, hdcur⟩, hmod⟩
          intro m hm1 hm2 hmodd
          by_cases heq : m = cur
          · subst heq; exact not_prime_of_mod_zero hd1 hdcur hmod
          · exact checkOddComps_sound fuel (cur + 2) hi ws' rest h (by omega) (by omega) m (by omega) hm2 hmodd
        · rw [if_neg hdok] at h; simp at h

/-- Walk a batch of `(gap, witnessList)` entries, accumulating `qAcc = ∏ pNext` for Bézout batch primality. -/
def walkBatch (entries : List (ℕ × List ℕ)) (idx p prevGap : ℕ) (score : ℤ) (qAcc : ℕ) :
    Option (ℕ × ℕ × ℕ × ℤ × ℕ) :=
  match entries with
  | [] => some (idx, p, prevGap, score, qAcc)
  | (g, ws) :: rest =>
    if g == 0 || g % 2 != 0 then none
    else
      let pNext := p + g
      match checkOddComps 80 (p + 2) pNext ws with
      | some [] =>
        walkBatch rest (idx + 1) pNext g (score + signDiff g prevGap) (qAcc * pNext)
      | _ => none

theorem walkBatch_sound : ∀ entries idx p prevGap score qAcc idxEnd pEnd gEnd scoreEnd qEnd,
    walkBatch entries idx p prevGap score qAcc = some (idxEnd, pEnd, gEnd, scoreEnd, qEnd) →
    1933 ≤ p → pEnd ≤ 3736489 → p % 2 = 1 →
    Nat.Coprime qEnd P_small →
    PrimeWalkOk idx p prevGap score →
    PrimeWalkOk idxEnd pEnd gEnd scoreEnd
  | [], idx, p, prevGap, score, qAcc, idxEnd, pEnd, gEnd, scoreEnd, qEnd, h, _, _, _, _, hok => by
    simp only [walkBatch, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact hok
  | (g, ws) :: rest, idx, p, prevGap, score, qAcc, idxEnd, pEnd, gEnd, scoreEnd, qEnd,
      h, hlo, hhi, hodd, hcopEnd, hok => by
    unfold walkBatch at h
    by_cases hbad : (g == 0 || g % 2 != 0) = true
    · rw [if_pos hbad] at h; simp at h
    · rw [if_neg hbad] at h
      dsimp only at h
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at hbad
      rcases hbad with ⟨hg0, hgeven⟩
      have hg_pos : 0 < g := by omega
      cases hchk : checkOddComps 80 (p + 2) (p + g) ws with
      | none => rw [hchk] at h; simp at h
      | some rem =>
        rw [hchk] at h
        cases rem with
        | cons _ _ => simp at h
        | nil =>
          simp only at h
          have haux : ∀ es i0 p0 pg0 sc0 qa0 i1 p1 g1 sc1 q1,
              walkBatch es i0 p0 pg0 sc0 qa0 = some (i1, p1, g1, sc1, q1) →
              p0 ≤ p1 ∧ qa0 ∣ q1 := by
            intro es
            induction es with
            | nil =>
              intro i0 p0 pg0 sc0 qa0 i1 p1 g1 sc1 q1 he
              simp only [walkBatch, Option.some.injEq, Prod.mk.injEq] at he
              rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨le_refl _, dvd_refl _⟩
            | cons e rs ih =>
              rcases e with ⟨ge, wse⟩
              intro i0 p0 pg0 sc0 qa0 i1 p1 g1 sc1 q1 he
              unfold walkBatch at he
              by_cases hb : (ge == 0 || ge % 2 != 0) = true
              · rw [if_pos hb] at he; simp at he
              · rw [if_neg hb] at he
                dsimp only at he
                cases hc : checkOddComps 80 (p0 + 2) (p0 + ge) wse with
                | none => rw [hc] at he; simp at he
                | some r' =>
                  rw [hc] at he
                  cases r' with
                  | cons _ _ => simp at he
                  | nil =>
                    simp only at he
                    have ⟨hp_le, hq_dvd⟩ := ih _ _ _ _ _ _ _ _ _ _ he
                    exact ⟨by omega, dvd_trans (dvd_mul_right qa0 (p0 + ge)) hq_dvd⟩
          have ⟨hple, hqdvd⟩ := haux rest _ _ _ _ _ _ _ _ _ _ h
          have hpnext_dvd : p + g ∣ qEnd := dvd_trans (dvd_mul_left (p + g) qAcc) hqdvd
          have hpnext_cop : Nat.Coprime (p + g) P_small := hcopEnd.coprime_dvd_left hpnext_dvd
          have hpnext_prime : Nat.Prime (p + g) :=
            prime_of_coprime_Psmall (by omega) (by omega) hpnext_cop
          have hnone : ∀ m, p < m → m < p + g → ¬ Nat.Prime m := by
            intro m hm1 hm2
            by_cases hmev : m % 2 = 0
            · exact not_prime_of_mod_zero (by omega) (by omega) hmev
            · exact checkOddComps_sound 80 (p + 2) (p + g) ws [] hchk (by omega) (by omega)
                m (by omega) hm2 (by omega)
          have hok' := primeWalkOk_step hok hg_pos hpnext_prime hnone
          exact walkBatch_sound rest (idx + 1) (p + g) g (score + signDiff g prevGap) (qAcc * (p + g))
            idxEnd pEnd gEnd scoreEnd qEnd h (by omega) hhi (by omega) hcopEnd hok'

/-- Single-call entry point used by each Bézout shard batch. -/
def checkBatch (entries : List (ℕ × List ℕ))
    (idx0 p0 g0 : ℕ) (s0 : ℤ)
    (idx1 p1 g1 : ℕ) (s1 : ℤ)
    (qVal uVal vVal : ℕ) : Bool :=
  (uVal * qVal == vVal * P_small + 1) &&
  match walkBatch entries idx0 p0 g0 s0 1 with
  | some (iE, pE, gE, sE, qE) =>
    iE == idx1 && pE == p1 && gE == g1 && sE == s1 && qE == qVal
  | none => false

theorem checkBatch_sound (entries : List (ℕ × List ℕ))
    (idx0 p0 g0 : ℕ) (s0 : ℤ)
    (idx1 p1 g1 : ℕ) (s1 : ℤ)
    (qVal uVal vVal : ℕ)
    (hlo : 1933 ≤ p0) (hhi : p1 ≤ 3736489) (hodd : p0 % 2 = 1)
    (hchk : checkBatch entries idx0 p0 g0 s0 idx1 p1 g1 s1 qVal uVal vVal = true)
    (hok : PrimeWalkOk idx0 p0 g0 s0) :
    PrimeWalkOk idx1 p1 g1 s1 := by
  unfold checkBatch at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hbez, hwalk⟩
  cases hw : walkBatch entries idx0 p0 g0 s0 1 with
  | none => rw [hw] at hwalk; simp at hwalk
  | some res =>
    rcases res with ⟨iE, pE, gE, sE, qE⟩
    rw [hw] at hwalk
    simp only [Bool.and_eq_true, beq_iff_eq] at hwalk
    rcases hwalk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hcop : Nat.Coprime qE P_small := coprime_of_bezout hbez
    exact walkBatch_sound entries idx0 p0 g0 s0 1 iE pE gE sE qE hw hlo hhi hodd hcop hok

end OeisA92243Core
