module

public import Lift30.Background.Orders.Corona28Close

/-!
# The actual geometric progression behind the phase progression

The phase quotient records an arithmetic progression. The same product
equalities hold after raising points to the common orbit order. Thus
the completed set is exactly a union of equally rotated regular h-gons,
with an infinite-order step.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h k i j : ℕ} {a b x y g : ℂ} {r δ : ℝ}

/-- An orientation and representatives of the phase progression. -/
structure Track (P : Finset ℂ) (a g : ℂ) : Prop where
  start : a∈P
  next : a*g∈P
  unit : ‖g‖=1
  infinite : Aperiodic g
  trace : ∀ i<classes P, phase a + i*phase g ∈ P.image phase

theorem track_of_progression (hu : UnitSet P) (ht : 2≤classes P) (hd : δ≠0)
    (he : ∀ i<classes P, r+i*δ∈P.image phase) :
    ∃ a g:ℂ, Track P a g ∧ phase a = r ∧ phase g = δ := by
  have h₀ : r∈P.image phase := by simpa using he 0 (by omega)
  have h₁ : r+δ∈P.image phase := by simpa using he 1 (by omega)
  obtain ⟨a,ha,ha'⟩ := mem_image.mp h₀
  obtain ⟨b,hb,hb'⟩ := mem_image.mp h₁
  have hg : ‖b/a‖=1 := by rw [norm_div,hu _ hb,hu _ ha,div_one]
  have hp : phase (b/a) = δ := by
    rw [phase_div (hu _ hb) (hu _ ha),ha',hb']
    ring
  refine ⟨a,b/a,⟨ha,?_,hg,(aperiodic_iff hg).mpr (hp ▸ hd),?_⟩,ha',hp⟩
  · rw [mul_comm,div_mul_cancel₀ _ (unit_ne (hu _ ha))]
    exact hb
  rw [ha',hp]
  exact he

theorem Common.track (o : Common P h) : ∃ a g:ℂ, Track P a g := by
  obtain ⟨r,δ,hd,he⟩ := phase_ruler o.unit o.small
  have hs : ∀ i<classes P, r+i*(-δ)∈P.image phase := by
    intro i hi
    rw [he]
    exact mem_image.mpr ⟨i,mem_range.mpr hi,by ring⟩
  obtain ⟨a,g,ht,_⟩ := track_of_progression o.unit o.width (neg_ne_zero.mpr hd.ne') hs
  exact ⟨a,g,ht⟩

namespace Track

variable (w : Track P a g)
include w

theorem power (o : Common P h) (hi : i<classes P) (hx : x∈P)
    (he : phase x = phase a + i*phase g) :
    x^h = (a*g^i)^h := by
  induction i generalizing x with
  | zero =>
    simp at he ⊢
    exact (o.eq_iff hx w.start).mpr he
  | succ i ih =>
    have hi' : i<classes P := by omega
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (w.trace i hi')
    have hprod : phase (x*a) = phase (b*(a*g)) := by
      rw [phase_mul (o.unit _ hx) (o.unit _ w.start),phase_mul (o.unit _ hb) (o.unit _ w.next),
        phase_mul (o.unit _ w.start) w.unit,he,hb']
      push_cast
      ring
    have hm := (o.product_iff (mul_mem_mul hx w.start) (mul_mem_mul hb w.next)).mpr hprod
    rw [mul_pow,mul_pow,ih hi' hb hb',←mul_pow (a*g^i) (a*g),
      show a*g^i*(a*g) = a*g^(i+1)*a by rw [pow_succ];ring,mul_pow] at hm
    exact mul_right_cancel₀ (pow_ne_zero _ (unit_ne (o.unit _ w.start))) hm

theorem quotient (o : Common P h) :
    P.image (·^h) = (arc (g^h) (classes P)).image (a^h*·) := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (w.trace i hi)
    refine mem_image.mpr ⟨b,hb,?_⟩
    rw [w.power o hi hb hb',mul_pow,←pow_mul,mul_comm i h,pow_mul]
  have hi : Function.Injective (fun z : ℂ => a^h*z) :=
    fun _ _ he => mul_left_cancel₀ (pow_ne_zero _ (unit_ne (o.unit _ w.start))) he
  have hi' : Set.InjOn (fun i : ℕ => (g^h)^i) ↑(range (classes P)) := by
    intro i hi j hj he
    exact (w.infinite.distinct o.pos (classes P)).inj (pow_ne_zero _ (unit_ne w.unit))
      (mem_range.mp hi) (mem_range.mp hj) he
  rw [o.power_card,card_image_of_injective _ hi,arc,card_image_of_injOn hi',card_range]

theorem layers_fill (o : Common P h) :
    fill P h = (layers g h (classes P)).image (a*·) := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_layers.mp hx
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (w.trace i hi)
    refine (in_fill o.pos).mpr ⟨b,hb,?_⟩
    rw [w.power o hi hb hb',←mul_assoc,mul_pow _ u,(mem_roots o.pos).mp hu,mul_one]
  have hi : Function.Injective (fun z : ℂ => a*z) :=
    fun _ _ he => mul_left_cancel₀ (unit_ne (o.unit _ w.start)) he
  rw [o.completion_card,card_image_of_injective _ hi,
    layers_size o.pos (unit_ne w.unit) (w.infinite.distinct o.pos (classes P)) le_rfl]

theorem containment (o : Common P h) :
    P ⊆ (layers g h (classes P)).image (a*·) :=
  (fill_sub o.pos P).trans (w.layers_fill o).subset

theorem products_fill (o : Common P h) :
    fill (P*P) h = (layers g h (2*classes P-1)).image (a^2*·) := by
  have hv := o.width
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [←layers_mul o.pos (show 0<classes P by omega)] at hx
    obtain ⟨u₀,hu₀,v₀,hv₀,rfl⟩ := mem_mul.mp hx
    have hm : ∀ z∈layers g h (classes P), ∃ b∈P, b^h=(a*z)^h := by
      intro z hz
      apply (in_fill o.pos).mp
      rw [w.layers_fill o]
      exact mem_image_of_mem _ hz
    obtain ⟨u,hu,hu'⟩ := hm u₀ hu₀
    obtain ⟨v,hv,hv'⟩ := hm v₀ hv₀
    refine (in_fill o.pos).mpr ⟨_,mul_mem_mul hu hv,?_⟩
    rw [mul_pow,hu',hv',←mul_pow,pow_two,mul_mul_mul_comm a u₀]
  have hi : Function.Injective (fun z : ℂ => a^2*z) :=
    fun _ _ he => mul_left_cancel₀ (pow_ne_zero _ (unit_ne (o.unit _ w.start))) he
  rw [o.product_completion_card,card_image_of_injective _ hi,
    layers_size o.pos (unit_ne w.unit) (w.infinite.distinct o.pos (2*classes P-1)) le_rfl]

end Track

end Directions.Corona
