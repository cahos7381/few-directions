module

public import Lift30.Flows.Normalize

/-! # One common tangent gauge throughout a spatial window

A second, enlarged supply of boxes shifted by the central height h
makes every target in the original window visible with uniformly good
angles. Each target may use different anchors. The final two reference
particles are the same for the entire window.
-/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*} {v u A B : I → ℝ} {τ d : J → ℝ}
    {E : I → I → J → Prop} {W : Set J} {w : Fin 6 → ℝ}
    {h g η ρ M R C Z T H : ℝ} {p q : I}

def windowScale (g : ℝ) : ℝ := 256/g

def windowCost (g : ℝ) : ℝ := (2+4/g)*targetCost g

theorem ArcScale.windowScale_bounds (D : ArcScale h g) :
    1 ≤ windowScale g ∧ 13 ≤ windowScale g*(g/16) := by
  unfold windowScale
  constructor
  · apply (le_div_iff₀ D.pos).mpr
    linarith only [D.small]
  · rw [← mul_div_assoc,div_mul_cancel₀ _ D.pos.ne']
    norm_num

theorem NearArc.height {x y : ℝ} (D : ArcScale h g) (hx : NearArc h g x y) :
    |y| ≤ 13 := by
  have h₁ := arc_lipschitz D.center hx.1 D.center
  rw [show anchorArc h h = h by unfold anchorArc; ring] at h₁
  have h₂ := abs_sub_le y (anchorArc h x) h
  have h₃ := abs_add_le (y-h) h
  rw [sub_add_cancel] at h₃
  linarith only [h₁,h₂,h₃,abs_sub x h,hx.1,hx.2,D.center,D.square,D.small]

theorem Tangent.display_scale (hd : Tangent v τ E A B d) (ht : T ≠ 0) :
    Tangent v (fun k => τ k/T) E (fun i => T*A i) B d := by
  intro i j k he
  simp only [← mul_sub,← mul_assoc,div_mul_cancel₀ _ ht]
  exact hd i j k he

theorem Tangent.shrink_display (hd : Tangent v (fun k => τ k/(C*R)) E A B d) :
    Tangent v (fun k => τ k/R) E (fun i => A i/C) B d := by
  intro i j k he
  simp only [← sub_div,← mul_div_assoc,div_mul_eq_mul_div,div_div]
  simpa only [div_mul_eq_mul_div,mul_comm C R] using hd i j k he

theorem display_equation (hs : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j))
    (Z T : ℝ) :
    ∀ i j k, E i j k →
      display u Z T i-display u Z T j = (τ k/T)*(v i-v j) := by
  intro i j k he
  unfold display
  rw [← sub_div,sub_sub_sub_cancel_right,hs i j k he,div_mul_eq_mul_div]

theorem shifted_target {i : I} (hT : 0 < T) (hu : |u i-Z| ≤ 13*R)
    (hR : 13*R ≤ T*(g/16)) :
    |display u (Z-h*T) T i-h| ≤ g/16 := by
  have he : display u (Z-h*T) T i-h = (u i-Z)/T := by
    unfold display
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  exact (hu.trans hR).trans_eq (mul_comm _ _)

namespace TangentSupply

variable (D : TangentSupply v u τ E W w h g η ρ M)
include D

theorem reference_pair (hR : M < R) (hbox : RichBoxes v u w h g ρ Z R) :
    ∃ p q, g ≤ |v q-v p| ∧ |u p-Z| ≤ 13*R ∧ |u q-Z| ≤ 13*R := by
  have hR₀ := D.threshold.trans_lt hR
  obtain ⟨L,hL,_⟩ := D.sparse R hR
  obtain ⟨C,hC⟩ := hbox
  have hne : ∀ i, (C i).Nonempty := by
    intro i
    have hsize := (hC i).1
    rw [abs_of_pos hR₀] at hsize
    apply Finset.card_pos.mp
    have hp : 0 < ((C i).card : ℝ) := lt_of_le_of_lt (by positivity) (hL.trans_le hsize)
    exact_mod_cast hp
  obtain ⟨p,hp⟩ := hne 0
  obtain ⟨q,hq⟩ := hne 5
  have hdist : ∀ i, ∀ a ∈ C i, |u a-Z| ≤ 13*R := by
    intro i a ha
    have h₀ := NearArc.height D.centers.scale (D.centers.near (D.bounded a) ((hC i).2 a ha))
    unfold display at h₀
    rw [abs_div,abs_of_pos hR₀] at h₀
    exact (div_le_iff₀ hR₀).mp h₀
  exact ⟨p,q,D.centers.gap (by decide : (5:Fin 6) ≠ 0) ((hC _).2 q hq) ((hC _).2 p hp),
    hdist 0 p hp,hdist 5 q hq⟩

theorem bounded_window_aux (hd : Tangent v τ E A B d) (hR : M < R)
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hsize : 13 ≤ C*(g/16))
    (hbound : HeavyBound τ d W (C*R) H)
    (hbox : RichBoxes v u w h g ρ Z R)
    (hwide : RichBoxes v u w h g ρ (Z-h*(C*R)) (C*R)) :
    ∃ a b : I → ℝ, Tangent v (fun k => τ k/R) E a b d ∧
      ∀ i, |u i-Z| ≤ 13*R → MarkBound a b (windowCost g*H) i := by
  obtain ⟨p,q,hgap,hp,hq⟩ := D.reference_pair hR hbox
  have hR₀ := D.threshold.trans_lt hR
  have ht := hR.trans_le (le_mul_of_one_le_left hR₀.le hC)
  have hT := D.threshold.trans_lt ht
  let y := display u (Z-h*(C*R)) (C*R)
  let A₀ := fun i => C*R*A i
  let a := gaugeA v A₀ p q
  let b := gaugeB v y A₀ B p q
  have h₀ : Tangent v (fun k => τ k/(C*R)) E a b d :=
    (hd.display_scale hT.ne').gauge (display_equation D.secant _ _) p q
  refine ⟨fun i => a i/C,b,h₀.shrink_display,?_⟩
  intro i hi
  have hs : 13*R ≤ C*R*(g/16) := by
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right hsize hR₀.le
  have height : ∀ j, |u j-Z| ≤ 13*R → |y j-h| ≤ g/16 :=
    fun _ hj => shifted_target hT hj hs
  have hy : |y i-y p| ≤ 2 := by
    have h₁ := abs_sub_le (y i) h (y p)
    rw [abs_sub_comm h (y p)] at h₁
    linarith only [h₁,height i hi,height p hp,D.centers.scale.small]
  have hb : HeavyBound τ d W (shrinkFactor g * |C*R|) H := by
    rw [abs_of_pos hT]
    intro l hl hτ
    exact hbound l hl (hτ.trans (mul_le_of_le_one_left hT.le
      (shrink_lt D.centers.scale.pos).le))
  have ht' : M < |C*R| := by rwa [abs_of_pos hT]
  obtain ⟨x,z,hm⟩ := D.three_marks hd ht' hH hb hwide
    (p:=p) (q:=q) (r:=i) (.inr (height p hp)) (.inr (height q hq)) (.inr (height i hi))
  have ha : MarkBound a b (windowCost g*H) i := by
    unfold windowCost
    rw [mul_assoc]
    exact gauge_fixed_bound (mul_nonneg (targetCost_pos D.centers.scale.pos).le hH)
      D.centers.scale.pos hgap (hm p (.inl rfl)) (hm q (.inr (.inl rfl)))
      (hm i (.inr (.inr rfl))) (D.speeds_bound i p) hy
  refine ⟨?_,ha.2⟩
  have hpos := zero_lt_one.trans_le hC
  rw [abs_div,abs_of_pos hpos]
  exact (div_le_self (abs_nonneg _) hC).trans ha.1

theorem bounded_window (hd : Tangent v τ E A B d) (hR : M < R)
    (hH : 0 ≤ H) (hbound : HeavyBound τ d W (windowScale g*R) H)
    (hbox : RichBoxes v u w h g ρ Z R)
    (hwide : RichBoxes v u w h g ρ (Z-h*(windowScale g*R)) (windowScale g*R)) :
    ∃ a b : I → ℝ, Tangent v (fun k => τ k/R) E a b d ∧
      ∀ i, |u i-Z| ≤ 13*R → MarkBound a b (windowCost g*H) i :=
  D.bounded_window_aux hd hR hH D.centers.scale.windowScale_bounds.1
    D.centers.scale.windowScale_bounds.2 hbound hbox hwide

end TangentSupply

end Lift30
