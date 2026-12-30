/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowCapacity

/-!
# Shifting an arbitrary circular set to a closed phase interval
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def normed (P : Finset ℂ) (a : ℂ) := P.image (·/a)

theorem normed_eq (ha : a≠0) :
    normed P a=P.image (multiplyBy a⁻¹ (inv_ne_zero ha)) := by
  apply image_congr
  intro x _
  simp [multiplyBy_apply,div_eq_mul_inv,mul_comm]

theorem normed_card (ha : a≠0) : (normed P a).card=P.card := by
  rw [normed_eq ha,card_image_of_injective _ (AffineEquiv.injective _)]

theorem normed_count (ha : a≠0) : (products (normed P a)).card=(products P).card := by
  rw [normed_eq ha,prod_card,prod_card,card_codes_affine]

theorem normed_centre (ha : a≠0) :
    (codes (insert 0 (normed P a))).card=(codes (insert 0 P)).card := by
  let F := multiplyBy a⁻¹ (inv_ne_zero ha)
  have h : insert 0 (normed P a) = (insert 0 P).image F := by
    rw [image_insert,normed_eq ha,show F 0=0 by simp [F,multiplyBy_apply]]
  rw [h,card_codes_affine]

theorem normed_anti (ha : a≠0) (hp : AntipodeFree P) : AntipodeFree (normed P a) := by
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  rw [←neg_div] at he
  exact hp _ hu ((div_left_inj₀ ha).mp he ▸ hv)

theorem normed_pool (ha : a≠0) : pool (normed P a) ⊆ pool P := by
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp ht
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hx
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hy
  obtain ⟨p₀,hp₀,rfl⟩ := mem_image.mp hp
  obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
  obtain ⟨b₀,hb₀,rfl⟩ := mem_image.mp hb
  obtain ⟨c₀,hc₀,rfl⟩ := mem_image.mp hc
  rw [div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_ne_zero ha ha)]
  exact mem_div.mpr ⟨_,mul_mem_mul hp₀ hq₀,_,mul_mem_mul hb₀ hc₀,rfl⟩

theorem normed_layer (ha : a≠0) (hx : x/a∈Directions.layer h (1*w^k)) :
    x∈Directions.layer h (a*w^k) := by
  obtain ⟨u,hu,he⟩ := mem_image.mp hx
  rw [one_mul] at he
  exact mem_image.mpr ⟨_,hu,by rw [mul_assoc,he,mul_div_cancel₀ _ ha]⟩

theorem Packed.normed_of (hp : Packed (normed P a) 1 w h k)
    (ha : ‖a‖=1) (hx : a∈P) : Packed P a w h k := by
  have hn := unit_ne ha
  refine ⟨{hp.frame with anchor := ha},?_,hx,?_,normed_pool hn hp.stride,
    hp.roots.trans (normed_pool hn),?_⟩
  · intro z hz
    obtain ⟨i,hi,hu⟩ := mem_stack.mp (hp.sub (mem_image_of_mem _ hz))
    exact mem_stack.mpr ⟨i,hi,normed_layer hn hu⟩
  · obtain ⟨x,hx,hw⟩ := hp.last
    obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
    exact ⟨x₀,hx₀,normed_layer hn hw⟩
  simpa only [normed_count hn,normed_card hn] using hp.size

/-- One needs only a bound on the population at the upper endpoint. -/
structure Span (P : Finset ℂ) (a b : ℂ) : Prop where
  unit : UnitSet P
  first : a∈P
  last : b∈P
  strict : φ a<φ b
  bounds : ∀ x∈P, φ a≤φ x ∧ φ x≤φ b

namespace Span
variable (o : Span P a b)
include o

theorem start : ‖a‖=1 := o.unit _ o.first

theorem normalized : Arc (normed P a) (b/a) := by
  have hn := unit_ne o.start
  refine ⟨?_,mem_image.mpr ⟨a,o.first,div_self hn⟩,mem_image_of_mem _ o.last,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [norm_div,o.unit _ hu,o.start,div_one]
  · rw [phase_div (o.unit _ o.last) o.start]
    exact sub_pos.mpr o.strict
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [phase_div (o.unit _ hu) o.start,phase_div (o.unit _ o.last) o.start]
  exact ⟨sub_nonneg.mpr (o.bounds _ hu).1,sub_le_sub_right (o.bounds _ hu).2 _⟩

theorem adjusted : (cell (normed P a) (φ (b/a))).card≤(cell P (φ b)).card := by
  have h : cell (normed P a) (φ (b/a)) ⊆ (cell P (φ b)).image (·/a) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_cell.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [phase_div (o.unit _ hy) o.start,phase_div (o.unit _ o.last) o.start] at he
    exact mem_image.mpr ⟨_,mem_cell.mpr ⟨hy,by linarith⟩,rfl⟩
  exact (card_le_card h).trans card_image_le

theorem pack (hs : 2*(codes P).card + 3*(cell P (φ b)).card + 14 ≤ 5*P.card) :
    ∃ w h k, Packed P a w h k := by
  have hs' := o.normalized.small (by
    rw [normed_card (unit_ne o.start),normed_count (unit_ne o.start),prod_card]
    have := o.adjusted
    omega)
  obtain ⟨w,h,k,hp⟩ := (show Short (normed P a) (b/a) from ⟨o.normalized,hs'⟩).packed
  exact ⟨w,h,k,hp.normed_of o.start o.first⟩

theorem centre (ha : AntipodeFree P) :
    5*P.card < 2*(codes (insert 0 P)).card + 3*(cell P (φ b)).card + 14 := by
  have h := o.normalized.radial_bound (normed_anti (unit_ne o.start) ha)
  rw [normed_card (unit_ne o.start),halo_count o.normalized.unit,normed_centre (unit_ne o.start)] at h
  have := o.adjusted
  omega

end Span

end Directions.BandGap.Lift.Drop.Gram.Window
