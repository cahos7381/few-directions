module

public import Lift30.Incidence.TangentSupply

/-! # Direct enlargement of the bound for any tangent residual -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*}
variable {v u A B : I → ℝ} {τ d : J → ℝ} {E : I → I → J → Prop} {W : Set J}
    {w : Fin 6 → ℝ} {h g η ρ M H t Z R : ℝ} {p q r : I} {k : J}

theorem mark_edge_bound {y : I → ℝ}
    (hp : MarkBound A B H p) (hq : MarkBound A B H q)
    (hs : |secTime v y p q| ≤ 1) :
    |markEdge v y A B p q| ≤ 4*H := by
  unfold markEdge
  have ht := abs_sub (B p-B q) (secTime v y p q*(A p-A q))
  rw [abs_mul] at ht
  linarith only [ht,mul_le_of_le_one_left (abs_nonneg (A p-A q)) hs,
    abs_sub (A p) (A q),abs_sub (B p) (B q),hp.1,hp.2,hq.1,hq.2]

namespace TangentSupply

variable (D : TangentSupply v u τ E W w h g η ρ M)
include D

/-- Small heavy-label errors control all three target marks in one gauge. -/
theorem three_marks (hd : Tangent v τ E A B d) (ht : M < |t|)
    (hH : 0 ≤ H) (hbound : HeavyBound τ d W (shrinkFactor g * |t|) H)
    (hbox : RichBoxes v u w h g ρ Z t)
    (hp : TargetLevel v (display u Z t) h g p)
    (hq : TargetLevel v (display u Z t) h g q)
    (hr : TargetLevel v (display u Z t) h g r) :
    ∃ a b, ∀ i, i = p ∨ i = q ∨ i = r →
      MarkBound (gaugeA v (fun i => t*A i) a b)
        (gaugeB v (display u Z t) (fun i => t*A i) B a b) (targetCost g*H) i := by
  obtain ⟨C,hC⟩ := hbox
  obtain ⟨L,hL,hclock⟩ := D.sparse _ ht
  obtain ⟨F,hF,hbad⟩ := forbidden_sets E L D.matching
  have hsize : ∀ i, 16*L.card < (C i).card := by
    intro i
    have hn := hL.trans_le (hC i).1
    exact_mod_cast hn
  have ht₀ := abs_pos.mp (D.threshold.trans_lt ht)
  have he : ∀ i j, i ≠ j → FrameWindow v u g t i j → j ∉ F i →
      EdgeBound v (display u Z t) (fun i => t*A i) B H i j := by
    intro i j hij hf hne
    rcases hclock i j hij (hf.smaller D.centers.scale.pos ht₀) with ⟨l,hl,he⟩ | ⟨l,hl,he⟩
    · have hs := D.at_edge hij he
      have hsmall := hf.bound D.centers.scale.pos ht₀
      rw [hs] at hsmall
      unfold EdgeBound
      rw [hd.edge ht₀ he hs Z,abs_mul]
      exact mul_le_mul (D.speeds_bound i j) (hbound l hl hsmall) (abs_nonneg _)
        (by norm_num)
    exact (hne (hbad i j l hl he)).elim
  obtain ⟨f,hframe,hp',hq',hr'⟩ := D.centers.mark_frame D.speeds D.bounded C
    (fun i => (hC i).2) hp hq hr F L.card hF hsize he
  refine ⟨f 0,f 1,?_⟩
  rintro i (rfl|rfl|rfl)
  · exact hframe.target hH hp'
  · exact hframe.target hH hq'
  · exact hframe.target hH hr'

theorem meeting_bound (hd : Tangent v τ E A B d) (hk : k ∈ W)
    (ht : M < |τ k|) (hH : 0 ≤ H)
    (hbound : HeavyBound τ d W (shrinkFactor g * |τ k|) H) :
    |d k| ≤ growthFactor g η * H := by
  obtain ⟨p,q,hgap,he,hbox⟩ := D.meeting k hk ht
  have hne : p ≠ q := fun h => (sub_ne_zero.mp (abs_pos.mp (D.gap.trans_le hgap))) (congrArg v h)
  have hs := D.at_edge hne he
  have ht₀ := abs_pos.mp (D.threshold.trans_lt ht)
  let Z := u p - τ k*v p
  have hp : TargetLevel v (display u Z (τ k)) h g p := by
    left
    apply (div_eq_iff ht₀).mpr
    unfold Z
    ring
  have hq : TargetLevel v (display u Z (τ k)) h g q := by
    left
    apply (div_eq_iff ht₀).mpr
    unfold Z
    linarith only [D.secant p q k he]
  obtain ⟨a,b,hmarks⟩ := D.three_marks hd ht hH hbound hbox hp hq hp
  have hs' : |secTime v (display u Z (τ k)) p q| ≤ 1 := by
    rw [display_sec,hs,div_self ht₀,abs_one]
  have hu := mark_edge_bound (hmarks p (.inl rfl)) (hmarks q (.inr (.inl rfl))) hs'
  rw [markEdge_gauge D.speeds,hd.edge ht₀ he hs,abs_mul] at hu
  have hval : |d k| ≤ 4*targetCost g*H/η := by
    apply (le_div_iff₀' D.gap).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans hu
  rw [← div_mul_eq_mul_div] at hval
  unfold growthFactor
  linarith only [hval,hH]

/-- One-step enlargement. The same argument applies to any quadratic
residual, so a separate polynomial growth proof is unnecessary. -/
theorem enlarge (hd : Tangent v τ E A B d) (hR : M ≤ R) (hH : 0 ≤ H)
    (hbound : HeavyBound τ d W R H) :
    HeavyBound τ d W (R/shrinkFactor g) (growthFactor g η * H) := by
  intro k hk ht
  rcases le_or_gt |τ k| R with hs | hs
  · exact (hbound k hk hs).trans
      (le_mul_of_one_le_left hH (growth_ge_one D.centers.scale.pos D.gap))
  apply D.meeting_bound hd hk (hR.trans_lt hs) hH
  have hle := (le_div_iff₀' (shrink_pos D.centers.scale.small)).mp ht
  exact fun i hi hi' => hbound i hi (hi'.trans hle)

theorem enlarge_pow (hd : Tangent v τ E A B d) (hR : M ≤ R) (hH : 0 ≤ H)
    (hbound : HeavyBound τ d W R H) (n : ℕ) :
    HeavyBound τ d W ((1/shrinkFactor g)^n*R) ((growthFactor g η)^n*H) := by
  have hpos := shrink_pos D.centers.scale.small
  have h₁ : 1 < 1/shrinkFactor g :=
    (one_lt_div hpos).mpr (shrink_lt D.centers.scale.pos)
  have h₂ := growth_ge_one D.centers.scale.pos D.gap
  induction n with
  | zero => simpa using hbound
  | succ n ih =>
    have hs : M ≤ (1/shrinkFactor g)^n*R :=
      hR.trans (le_mul_of_one_le_left (D.threshold.trans hR) (one_le_pow₀ h₁.le))
    have hn : 0 ≤ (growthFactor g η)^n*H :=
      mul_nonneg (pow_nonneg (zero_le_one.trans h₂) n) hH
    have hb := D.enlarge hd hs hn ih
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,one_div,inv_mul_eq_div]
    simpa only [one_div] using hb

/-- A single constant suffices for every large radius and every tangent
solution. No subsequence of good radii is needed. -/
theorem uniform_enlargement (C : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (A B : I → ℝ) (d : J → ℝ), Tangent v τ E A B d →
      ∀ R H, M ≤ R → 0 ≤ H → HeavyBound τ d W R H →
        HeavyBound τ d W (C*R) (L*H) := by
  have hpos := shrink_pos D.centers.scale.small
  have h₁ : 1 < 1/shrinkFactor g :=
    (one_lt_div hpos).mpr (shrink_lt D.centers.scale.pos)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C h₁
  refine ⟨(growthFactor g η)^n,one_le_pow₀ (growth_ge_one D.centers.scale.pos D.gap),?_⟩
  intro A B d hd R H hR hH hb k hk ht
  exact D.enlarge_pow hd hR hH hb n k hk
    (ht.trans (mul_le_mul_of_nonneg_right hn.le (D.threshold.trans hR)))

theorem zero_on_heavy (hd : Tangent v τ E A B d) (hR : M ≤ R) (hR₀ : 0 < R)
    (hzero : ∀ k ∈ W, |τ k| ≤ R → d k = 0) :
    ∀ k ∈ W, d k = 0 := by
  intro k hk
  obtain ⟨L,_,hL⟩ := D.uniform_enlargement (|τ k|/R)
  have hb : HeavyBound τ d W R 0 := by
    intro l hl ht
    rw [hzero l hl ht,abs_zero]
  have hf := hL A B d hd R 0 hR le_rfl hb k hk
    (by rw [div_mul_cancel₀ _ hR₀.ne'])
  rwa [mul_zero,abs_nonpos_iff] at hf

end TangentSupply

end Lift30
