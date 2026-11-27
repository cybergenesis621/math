module

public import Erdos36Lower.Cert
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos36

/-! ## Section 1b: Rigorous Real Error Bounds for the Bit-Packed Trig Table -/

noncomputable def θ₀ : ℝ := Real.pi / (2 * (G_val : ℝ))

noncomputable def cosR (idx : ℕ) : ℝ :=
  ((cosU idx : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)

noncomputable def sinR (idx : ℕ) : ℝ :=
  ((sinU idx : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact h0
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hfc : 0 ≤ f' c := hnn c (le_of_lt hc.1)
    rw [hslope, le_div_iff₀ (by linarith)] at hfc
    linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by simp)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
          (by norm_num)
      exact (h1.sub h2).congr_deriv (by ring))
    (fun t ht => by linarith [Real.sin_le ht]) x hx
  linarith

lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
          (by norm_num; ring)
      exact h1.sub h2)
    (fun t ht => by linarith [one_sub_sq_div_two_le_cos ht]) x hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) (-(t - t ^ 3 / 6)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sub_cube_div_six_le_sin ht]) x hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_taylor4 ht]) x hx
  linarith

private lemma cosU_zero_eq : cosU 0 = 2 * SC_val := rfl
private lemma sinU_zero_eq : sinU 0 = SC_val := rfl
private lemma cosU_one_eq : cosU 1 = 1999945169 := rfl
private lemma sinU_one_eq : sinU 1 = 1010471784 := rfl

private lemma cosR_one_approx : |cosR 1 - Real.cos θ₀| ≤ 1 / (10 ^ 9 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ_lo : (3.141592 : ℝ) / 300 < θ₀ := by unfold θ₀ G_val; norm_num at *; linarith
  have hθ_hi : θ₀ < (3.141593 : ℝ) / 300 := by unfold θ₀ G_val; norm_num at *; linarith
  have hθ_nn : 0 ≤ θ₀ := by linarith
  have hlo := one_sub_sq_div_two_le_cos hθ_nn
  have hhi := cos_le_taylor4 hθ_nn
  have hsq_lo : ((3.141592 : ℝ) / 300) ^ 2 ≤ θ₀ ^ 2 := by nlinarith
  have hsq_hi : θ₀ ^ 2 ≤ ((3.141593 : ℝ) / 300) ^ 2 := by nlinarith
  have h4_hi : θ₀ ^ 4 ≤ ((3.141593 : ℝ) / 300) ^ 4 := by
    have : θ₀ ^ 4 = (θ₀ ^ 2) ^ 2 := by ring
    have h2 : ((3.141593 : ℝ) / 300) ^ 4 = (((3.141593 : ℝ) / 300) ^ 2) ^ 2 := by ring
    rw [this, h2]; nlinarith
  have hc1 : cosR 1 = ((1999945169 : ℝ) - 1000000000) / 1000000000 := by
    unfold cosR; rw [cosU_one_eq]; norm_num [SC_val]
  rw [hc1, abs_le]; constructor <;> linarith

private lemma sinR_one_approx : |sinR 1 - Real.sin θ₀| ≤ 3 / (10 ^ 9 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ_lo : (3.141592 : ℝ) / 300 < θ₀ := by unfold θ₀ G_val; norm_num at *; linarith
  have hθ_hi : θ₀ < (3.141593 : ℝ) / 300 := by unfold θ₀ G_val; norm_num at *; linarith
  have hθ_nn : 0 ≤ θ₀ := by linarith
  have hlo := sub_cube_div_six_le_sin hθ_nn
  have hhi := sin_le_taylor5 hθ_nn
  have hsq_lo : ((3.141592 : ℝ) / 300) ^ 2 ≤ θ₀ ^ 2 := by nlinarith
  have hsq_hi : θ₀ ^ 2 ≤ ((3.141593 : ℝ) / 300) ^ 2 := by nlinarith
  have h3_lo : ((3.141592 : ℝ) / 300) ^ 3 ≤ θ₀ ^ 3 := by
    have : θ₀ ^ 3 = θ₀ * θ₀ ^ 2 := by ring
    have h2 : ((3.141592 : ℝ) / 300) ^ 3 = ((3.141592 : ℝ) / 300) * ((3.141592 : ℝ) / 300) ^ 2 := by ring
    rw [this, h2]; nlinarith
  have h3_hi : θ₀ ^ 3 ≤ ((3.141593 : ℝ) / 300) ^ 3 := by
    have : θ₀ ^ 3 = θ₀ * θ₀ ^ 2 := by ring
    have h2 : ((3.141593 : ℝ) / 300) ^ 3 = ((3.141593 : ℝ) / 300) * ((3.141593 : ℝ) / 300) ^ 2 := by ring
    rw [this, h2]; nlinarith
  have h5_hi : θ₀ ^ 5 ≤ ((3.141593 : ℝ) / 300) ^ 5 := by
    have : θ₀ ^ 5 = θ₀ ^ 2 * θ₀ ^ 3 := by ring
    have h2 : ((3.141593 : ℝ) / 300) ^ 5 = ((3.141593 : ℝ) / 300) ^ 2 * ((3.141593 : ℝ) / 300) ^ 3 := by ring
    rw [this, h2]; nlinarith
  have hs1 : sinR 1 = ((1010471784 : ℝ) - 1000000000) / 1000000000 := by
    unfold sinR; rw [sinU_one_eq]; norm_num [SC_val]
  rw [hs1, abs_le]; constructor <;> linarith

private lemma checkTrigLoop_step (n k : ℕ) (h : checkTrigLoop n = true) (hk : k < n) :
    checkTrigStep k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [checkTrigLoop, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private lemma absDiff_real_le {a b B : ℕ} (h : Nat.ble (absDiff a b) B = true) :
    |(a : ℝ) - (b : ℝ)| ≤ (B : ℝ) := by
  have hle : (a - b) + (b - a) ≤ B := Nat.le_of_ble_eq_true h
  rw [abs_le]
  by_cases hab : a ≤ b
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le hab
    have h2 : b - a ≤ B := by omega
    have h3 : (b : ℝ) - (a : ℝ) ≤ (B : ℝ) := by
      have : b ≤ a + B := by omega
      have hr : (b : ℝ) ≤ (a : ℝ) + (B : ℝ) := by exact_mod_cast this
      linarith
    have h4 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    constructor <;> linarith
  · have hba : b ≤ a := by omega
    have h1 : b - a = 0 := Nat.sub_eq_zero_of_le hba
    have h3 : (a : ℝ) - (b : ℝ) ≤ (B : ℝ) := by
      have : a ≤ b + B := by omega
      have hr : (a : ℝ) ≤ (b : ℝ) + (B : ℝ) := by exact_mod_cast this
      linarith
    have h4 : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    constructor <;> linarith

private lemma trig_step_bounds (k : ℕ) (hk : k < 4 * G_val) :
    |cosR k| ≤ 1 ∧ |sinR k| ≤ 1 ∧
    |cosR (k + 1) - (cosR k * cosR 1 - sinR k * sinR 1)| ≤ 2 / (10 ^ 9 : ℝ) ∧
    |sinR (k + 1) - (sinR k * cosR 1 + cosR k * sinR 1)| ≤ 2 / (10 ^ 9 : ℝ) := by
  have hst := checkTrigLoop_step (4 * G_val) k trig_ok hk
  unfold checkTrigStep at hst
  simp only [Bool.and_eq_true] at hst
  obtain ⟨⟨⟨hu, hv⟩, hec⟩, hes⟩ := hst
  have hu' : (cosU k : ℝ) ≤ 2 * (SC_val : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hu
  have hv' : (sinU k : ℝ) ≤ 2 * (SC_val : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hv
  have hSpos : (0 : ℝ) < (SC_val : ℝ) := by norm_num [SC_val]
  have hSne : (SC_val : ℝ) ≠ 0 := ne_of_gt hSpos
  have hcu_nn : (0 : ℝ) ≤ (cosU k : ℝ) := Nat.cast_nonneg _
  have hsu_nn : (0 : ℝ) ≤ (sinU k : ℝ) := Nat.cast_nonneg _
  have hcb : |cosR k| ≤ 1 := by
    unfold cosR; rw [abs_le, div_le_iff₀ hSpos, le_div_iff₀ hSpos]; constructor <;> linarith
  have hsb : |sinR k| ≤ 1 := by
    unfold sinR; rw [abs_le, div_le_iff₀ hSpos, le_div_iff₀ hSpos]; constructor <;> linarith
  have hec_r := absDiff_real_le hec
  have hes_r := absDiff_real_le hes
  push_cast at hec_r hes_r
  have hc_id :
      cosR (k + 1) - (cosR k * cosR 1 - sinR k * sinR 1) =
        (((cosU (k + 1) : ℝ) * (SC_val : ℝ) + ((sinU k : ℝ) * (sinU 1 : ℝ) + (SC_val : ℝ) * ((cosU k : ℝ) + (cosU 1 : ℝ)))) -
         (((cosU k : ℝ) * (cosU 1 : ℝ) + (SC_val : ℝ) * ((sinU k : ℝ) + (sinU 1 : ℝ))) + (SC_val : ℝ) * (SC_val : ℝ))) /
        ((SC_val : ℝ) ^ 2) := by
    unfold cosR sinR; field_simp; ring
  have hs_id :
      sinR (k + 1) - (sinR k * cosR 1 + cosR k * sinR 1) =
        (((sinU (k + 1) : ℝ) * (SC_val : ℝ) + (SC_val : ℝ) * ((cosU k : ℝ) + (sinU k : ℝ) + (cosU 1 : ℝ) + (sinU 1 : ℝ))) -
         (((sinU k : ℝ) * (cosU 1 : ℝ) + (cosU k : ℝ) * (sinU 1 : ℝ) + 2 * (SC_val : ℝ) * (SC_val : ℝ)) + (SC_val : ℝ) * (SC_val : ℝ))) /
        ((SC_val : ℝ) ^ 2) := by
    unfold cosR sinR; field_simp; ring
  refine ⟨hcb, hsb, ?_, ?_⟩
  · rw [hc_id, abs_div, abs_of_pos (sq_pos_of_pos hSpos), div_le_iff₀ (sq_pos_of_pos hSpos)]
    calc _ ≤ (2000000000 : ℝ) := hec_r
      _ = 2 / (10 ^ 9 : ℝ) * (SC_val : ℝ) ^ 2 := by norm_num [SC_val]
  · rw [hs_id, abs_div, abs_of_pos (sq_pos_of_pos hSpos), div_le_iff₀ (sq_pos_of_pos hSpos)]
    calc _ ≤ (2000000000 : ℝ) := hes_r
      _ = 2 / (10 ^ 9 : ℝ) * (SC_val : ℝ) ^ 2 := by norm_num [SC_val]

private lemma rot_err_step {u v c s dx dy r δ : ℝ}
    (hcs : s ^ 2 + c ^ 2 = 1) (hr_nn : 0 ≤ r) (hδ_nn : 0 ≤ δ)
    (huv : u ^ 2 + v ^ 2 ≤ r ^ 2) (hd : dx ^ 2 + dy ^ 2 ≤ δ ^ 2) :
    ((u * c - v * s) + dx) ^ 2 + ((v * c + u * s) + dy) ^ 2 ≤ (r + δ) ^ 2 := by
  have hxy : (u * c - v * s) ^ 2 + (v * c + u * s) ^ 2 = u ^ 2 + v ^ 2 := by
    calc (u * c - v * s) ^ 2 + (v * c + u * s) ^ 2
        = (u ^ 2 + v ^ 2) * (s ^ 2 + c ^ 2) := by ring
      _ = u ^ 2 + v ^ 2 := by rw [hcs, mul_one]
  have hdot_sq : ((u * c - v * s) * dx + (v * c + u * s) * dy) ^ 2 ≤ (r * δ) ^ 2 := by
    have h1 : ((u * c - v * s) * dx + (v * c + u * s) * dy) ^ 2 ≤
        ((u * c - v * s) ^ 2 + (v * c + u * s) ^ 2) * (dx ^ 2 + dy ^ 2) := by
      nlinarith [sq_nonneg ((u * c - v * s) * dy - (v * c + u * s) * dx)]
    have h2 : (u ^ 2 + v ^ 2) * (dx ^ 2 + dy ^ 2) ≤ r ^ 2 * δ ^ 2 :=
      mul_le_mul huv hd (add_nonneg (sq_nonneg dx) (sq_nonneg dy)) (sq_nonneg r)
    rw [hxy] at h1
    nlinarith
  have hdot : (u * c - v * s) * dx + (v * c + u * s) * dy ≤ r * δ := by
    have habs : |(u * c - v * s) * dx + (v * c + u * s) * dy| ≤ r * δ := by
      rw [← abs_of_nonneg (mul_nonneg hr_nn hδ_nn)]
      exact sq_le_sq.mp hdot_sq
    exact (le_abs_self _).trans habs
  have hexp : ((u * c - v * s) + dx) ^ 2 + ((v * c + u * s) + dy) ^ 2 =
      ((u * c - v * s) ^ 2 + (v * c + u * s) ^ 2) +
      2 * ((u * c - v * s) * dx + (v * c + u * s) * dy) + (dx ^ 2 + dy ^ 2) := by ring
  rw [hexp, hxy]
  nlinarith

private lemma trig_err_sq (k : ℕ) (hk : k ≤ 4 * G_val) :
    (cosR k - Real.cos ((k : ℝ) * θ₀)) ^ 2 + (sinR k - Real.sin ((k : ℝ) * θ₀)) ^ 2 ≤
      ((k : ℝ) * (1 / (10 ^ 8 : ℝ))) ^ 2 := by
  induction k with
  | zero =>
    have hc0 : cosR 0 = 1 := by unfold cosR; rw [cosU_zero_eq]; norm_num [SC_val]
    have hs0 : sinR 0 = 0 := by unfold sinR; rw [sinU_zero_eq]; norm_num [SC_val]
    simp [hc0, hs0]
  | succ m ih =>
    have hm : m < 4 * G_val := Nat.lt_of_succ_le hk
    have ihm := ih (Nat.le_of_lt hm)
    obtain ⟨hcb, hsb, hce, hse⟩ := trig_step_bounds m hm
    have hc1 := cosR_one_approx
    have hs1 := sinR_one_approx
    -- Abstract all cosR/sinR terms as plain real variables so tactics never unfold cosPacked!
    generalize hcm : cosR m = cm at ihm hcb hce hse ⊢
    generalize hsm : sinR m = sm at ihm hsb hce hse ⊢
    generalize hcm1 : cosR (m + 1) = cm1 at hce ⊢
    generalize hsm1 : sinR (m + 1) = sm1 at hse ⊢
    generalize hco1 : cosR 1 = co1 at hc1 hce hse
    generalize hso1 : sinR 1 = so1 at hs1 hce hse
    have hcos_succ : Real.cos (((m + 1 : ℕ) : ℝ) * θ₀) =
        Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ - Real.sin ((m : ℝ) * θ₀) * Real.sin θ₀ := by
      push_cast; rw [add_mul, one_mul, Real.cos_add]
    have hsin_succ : Real.sin (((m + 1 : ℕ) : ℝ) * θ₀) =
        Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ + Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀ := by
      push_cast; rw [add_mul, one_mul, Real.sin_add]
    let u := cm - Real.cos ((m : ℝ) * θ₀)
    let v := sm - Real.sin ((m : ℝ) * θ₀)
    let dx := (cm1 - (cm * co1 - sm * so1)) + cm * (co1 - Real.cos θ₀) - sm * (so1 - Real.sin θ₀)
    let dy := (sm1 - (sm * co1 + cm * so1)) + sm * (co1 - Real.cos θ₀) + cm * (so1 - Real.sin θ₀)
    have hdx_abs : |dx| ≤ 6 / (10 ^ 9 : ℝ) := by
      have h1 : |cm * (co1 - Real.cos θ₀)| ≤ 1 / (10 ^ 9 : ℝ) := by
        rw [abs_mul]; nlinarith [abs_nonneg cm, abs_nonneg (co1 - Real.cos θ₀)]
      have h2 : |sm * (so1 - Real.sin θ₀)| ≤ 3 / (10 ^ 9 : ℝ) := by
        rw [abs_mul]; nlinarith [abs_nonneg sm, abs_nonneg (so1 - Real.sin θ₀)]
      have h3 := abs_sub ((cm1 - (cm * co1 - sm * so1)) + cm * (co1 - Real.cos θ₀)) (sm * (so1 - Real.sin θ₀))
      have h4 := abs_add_le (cm1 - (cm * co1 - sm * so1)) (cm * (co1 - Real.cos θ₀))
      dsimp only [dx]; linarith
    have hdy_abs : |dy| ≤ 6 / (10 ^ 9 : ℝ) := by
      have h1 : |sm * (co1 - Real.cos θ₀)| ≤ 1 / (10 ^ 9 : ℝ) := by
        rw [abs_mul]; nlinarith [abs_nonneg sm, abs_nonneg (co1 - Real.cos θ₀)]
      have h2 : |cm * (so1 - Real.sin θ₀)| ≤ 3 / (10 ^ 9 : ℝ) := by
        rw [abs_mul]; nlinarith [abs_nonneg cm, abs_nonneg (so1 - Real.sin θ₀)]
      have h3 := abs_add_le ((sm1 - (sm * co1 + cm * so1)) + sm * (co1 - Real.cos θ₀)) (cm * (so1 - Real.sin θ₀))
      have h4 := abs_add_le (sm1 - (sm * co1 + cm * so1)) (sm * (co1 - Real.cos θ₀))
      dsimp only [dy]; linarith
    have hd_sq : dx ^ 2 + dy ^ 2 ≤ (1 / (10 ^ 8 : ℝ)) ^ 2 := by
      have hdx2 : dx ^ 2 ≤ (6 / (10 ^ 9 : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg dx]) hdx_abs
      have hdy2 : dy ^ 2 ≤ (6 / (10 ^ 9 : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg dy]) hdy_abs
      have hnum : (6 / (10 ^ 9 : ℝ)) ^ 2 + (6 / (10 ^ 9 : ℝ)) ^ 2 ≤ (1 / (10 ^ 8 : ℝ)) ^ 2 := by norm_num
      linarith
    have hstep := rot_err_step (Real.sin_sq_add_cos_sq θ₀)
      (mul_nonneg (Nat.cast_nonneg m) (by norm_num)) (by norm_num) ihm hd_sq
    have hL : (cm1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ₀)) ^ 2 +
        (sm1 - Real.sin (((m + 1 : ℕ) : ℝ) * θ₀)) ^ 2 =
        ((u * Real.cos θ₀ - v * Real.sin θ₀) + dx) ^ 2 +
        ((v * Real.cos θ₀ + u * Real.sin θ₀) + dy) ^ 2 := by
      rw [hcos_succ, hsin_succ]; dsimp only [u, v, dx, dy]; ring
    have hR : (((m + 1 : ℕ) : ℝ) * (1 / (10 ^ 8 : ℝ))) ^ 2 =
        ((m : ℝ) * (1 / (10 ^ 8 : ℝ)) + 1 / (10 ^ 8 : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hL, hR]; exact hstep

lemma cosR_approx (idx : ℕ) :
    |cosR idx - Real.cos ((idx : ℝ) * θ₀)| ≤ 1 / (10 ^ 5 : ℝ) := by
  set r := idx % (4 * G_val)
  set q := idx / (4 * G_val)
  have hmod : cosR idx = cosR r := by
    unfold cosR cosU; simp [r]
  have hidx : (idx : ℝ) = (r : ℝ) + (q : ℝ) * (4 * (G_val : ℝ)) := by
    have hnat : idx = r + q * (4 * G_val) := by
      dsimp only [r, q]; rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod idx (4 * G_val)).symm
    exact_mod_cast hnat
  have hcos_per : Real.cos ((idx : ℝ) * θ₀) = Real.cos ((r : ℝ) * θ₀) := by
    rw [hidx, add_mul, mul_assoc, show (4 * (G_val : ℝ)) * θ₀ = 2 * Real.pi by
      unfold θ₀ G_val; ring]
    exact Real.cos_add_nat_mul_two_pi ((r : ℝ) * θ₀) q
  rw [hmod, hcos_per]
  have hr_le : r ≤ 4 * G_val := Nat.le_of_lt (Nat.mod_lt idx (by norm_num [G_val]))
  have hsq := trig_err_sq r hr_le
  have hr_r : (r : ℝ) ≤ 600 := by
    have : r ≤ 600 := by simpa [G_val] using hr_le
    exact_mod_cast this
  have h1 : (cosR r - Real.cos ((r : ℝ) * θ₀)) ^ 2 ≤ (1 / (10 ^ 5 : ℝ)) ^ 2 := by
    have h2 : ((r : ℝ) * (1 / (10 ^ 8 : ℝ))) ^ 2 ≤ (1 / (10 ^ 5 : ℝ)) ^ 2 := by
      have : (r : ℝ) * (1 / (10 ^ 8 : ℝ)) ≤ 1 / (10 ^ 5 : ℝ) := by linarith
      have hnn : 0 ≤ (r : ℝ) * (1 / (10 ^ 8 : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      nlinarith
    linarith [sq_nonneg (sinR r - Real.sin ((r : ℝ) * θ₀))]
  have h3 : |cosR r - Real.cos ((r : ℝ) * θ₀)| ≤ |1 / (10 ^ 5 : ℝ)| := sq_le_sq.mp h1
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / (10 ^ 5 : ℝ))] using h3

lemma sinR_approx (idx : ℕ) :
    |sinR idx - Real.sin ((idx : ℝ) * θ₀)| ≤ 1 / (10 ^ 5 : ℝ) := by
  set r := idx % (4 * G_val)
  set q := idx / (4 * G_val)
  have hmod : sinR idx = sinR r := by
    unfold sinR sinU; simp [r]
  have hidx : (idx : ℝ) = (r : ℝ) + (q : ℝ) * (4 * (G_val : ℝ)) := by
    have hnat : idx = r + q * (4 * G_val) := by
      dsimp only [r, q]; rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod idx (4 * G_val)).symm
    exact_mod_cast hnat
  have hsin_per : Real.sin ((idx : ℝ) * θ₀) = Real.sin ((r : ℝ) * θ₀) := by
    rw [hidx, add_mul, mul_assoc, show (4 * (G_val : ℝ)) * θ₀ = 2 * Real.pi by
      unfold θ₀ G_val; ring]
    exact Real.sin_add_nat_mul_two_pi ((r : ℝ) * θ₀) q
  rw [hmod, hsin_per]
  have hr_le : r ≤ 4 * G_val := Nat.le_of_lt (Nat.mod_lt idx (by norm_num [G_val]))
  have hsq := trig_err_sq r hr_le
  have hr_r : (r : ℝ) ≤ 600 := by
    have : r ≤ 600 := by simpa [G_val] using hr_le
    exact_mod_cast this
  have h1 : (sinR r - Real.sin ((r : ℝ) * θ₀)) ^ 2 ≤ (1 / (10 ^ 5 : ℝ)) ^ 2 := by
    have h2 : ((r : ℝ) * (1 / (10 ^ 8 : ℝ))) ^ 2 ≤ (1 / (10 ^ 5 : ℝ)) ^ 2 := by
      have : (r : ℝ) * (1 / (10 ^ 8 : ℝ)) ≤ 1 / (10 ^ 5 : ℝ) := by linarith
      have hnn : 0 ≤ (r : ℝ) * (1 / (10 ^ 8 : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      nlinarith
    linarith [sq_nonneg (cosR r - Real.cos ((r : ℝ) * θ₀))]
  have h3 : |sinR r - Real.sin ((r : ℝ) * θ₀)| ≤ |1 / (10 ^ 5 : ℝ)| := sq_le_sq.mp h1
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / (10 ^ 5 : ℝ))] using h3

noncomputable def IhatR (k : ℕ) : ℝ :=
  ((ihatPList.getD k 0 : ℝ) - (ihatNList.getD k 0 : ℝ)) / (DC_val : ℝ)

noncomputable def IinfR (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    (if (k / 2) % 2 = 0 then (4 : ℝ) else (-4 : ℝ)) / (((k + 1 : ℕ) : ℝ) * Real.pi)
  else 0

private lemma ihat_odd_bound {num m hat : ℝ} (hm : 0 < m)
    (hlo : (hat - 6 / (10 ^ 6 : ℝ)) * (m * Real.pi) ≤ num)
    (hhi : num ≤ (hat + 6 / (10 ^ 6 : ℝ)) * (m * Real.pi)) :
    |num / (m * Real.pi) - hat| ≤ 6 / (10 ^ 6 : ℝ) := by
  have hpos : 0 < m * Real.pi := mul_pos hm Real.pi_pos
  rw [abs_le]
  have h1 : hat - 6 / (10 ^ 6 : ℝ) ≤ num / (m * Real.pi) := (le_div_iff₀ hpos).mpr hlo
  have h2 : num / (m * Real.pi) ≤ hat + 6 / (10 ^ 6 : ℝ) := (div_le_iff₀ hpos).mpr hhi
  constructor <;> linarith

lemma IhatR_approx (k : ℕ) (hk : k < 12) :
    |IinfR k - IhatR k| ≤ if k % 2 = 0 then 6 / (10 ^ 6 : ℝ) else 0 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  interval_cases k
  · have h := ihat_odd_bound (num := 4) (m := 1) (hat := 127324 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]
  · have h := ihat_odd_bound (num := -4) (m := 3) (hat := -42441 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val, sub_eq_add_neg, neg_div] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]
  · have h := ihat_odd_bound (num := 4) (m := 5) (hat := 25465 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]
  · have h := ihat_odd_bound (num := -4) (m := 7) (hat := -18189 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val, sub_eq_add_neg, neg_div] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]
  · have h := ihat_odd_bound (num := 4) (m := 9) (hat := 14147 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]
  · have h := ihat_odd_bound (num := -4) (m := 11) (hat := -11575 / 100000) (by norm_num) (by linarith) (by linarith)
    simpa [IinfR, IhatR, ihatPList, ihatNList, DC_val, sub_eq_add_neg, neg_div] using h
  · simp [IinfR, IhatR, ihatPList, ihatNList, DC_val]


end Erdos36
