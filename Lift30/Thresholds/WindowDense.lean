/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterStack

/-!
# A dense restricted product set closes inside a finite subgroup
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


variable {G : Type*} [CommGroup G] [DecidableEq G] {U D : Finset G} {v w₀ t₀ : G}

/-- In applications, D is the image of all chord labels in a quotient group. -/
structure Small (U D : Finset G) : Prop where
  one : 1 ∈ U
  cross : ∀ x ∈ U, ∀ y ∈ U, x≠y → x*y ∈ D
  size : 2*D.card+10 ≤ 3*U.card

def common (U : Finset G) (v : G) := U ∩ U.image (v*·)

namespace Small
variable (hs₀ : Small U D)
include hs₀

theorem sub_image (hv : v∈U) : U.image (v*·) ⊆ insert (v*v) D := by
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  by_cases he : v=a
  · rw [←he];exact mem_insert_self ..
  exact mem_insert_of_mem (hs₀.cross _ hv _ ha he)

theorem large (hv : v∈U/U) : U.card + 6 ≤ 2*(common U v).card := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  let S := U.image (x*·)
  let T := U.image (y*·)
  have hd : S ∪ T ⊆ insert (x*x) (insert (y*y) D) := by
    intro z hz
    rcases mem_union.mp hz with ha|hb
    · rcases mem_insert.mp (hs₀.sub_image hx ha) with he|ha
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (mem_insert_of_mem ha)
    exact mem_insert_of_mem (hs₀.sub_image hy hb)
  have hc := (card_le_card hd).trans (card_insert_le ..)
  have hd' := card_insert_le (y*y) D
  have hu := card_inter_add_card_union S T
  have hs : S.card=U.card := card_image_of_injective _ (mul_right_injective x)
  have ht : T.card=U.card := card_image_of_injective _ (mul_right_injective y)
  have hi : (S∩T).card ≤ (common U (x/y)).card := by
    apply card_le_card_of_injOn (fun z => z/y) _ (fun _ _ _ _ e => div_left_injective e)
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    obtain ⟨a,ha,he⟩ := mem_image.mp h₁
    obtain ⟨b,hb,he'⟩ := mem_image.mp h₂
    refine mem_inter.mpr ⟨by dsimp;rw [←he',mul_div_cancel_left];exact hb,?_⟩
    exact mem_image.mpr ⟨a,ha,by dsimp;rw [←he,div_mul_eq_mul_div]⟩
  have := hs₀.size
  omega

theorem quotient (hv : v∈U) : v∈U/U := mem_div.mpr ⟨v,hv,1,hs₀.one,div_one v⟩

omit hs₀ in
theorem inv (hv : v∈U/U) : v⁻¹∈U/U := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  exact mem_div.mpr ⟨y,hy,x,hx,(inv_div x y).symm⟩

theorem mul (hv : v∈U/U) (hw : w₀∈U/U) : v*w₀∈U/U := by
  have h₁ := hs₀.large (inv hv)
  have h₂ := hs₀.large hw
  have hi := card_inter_add_card_union (common U v⁻¹) (common U w₀)
  have hu := card_le_card (show common U v⁻¹ ∪ common U w₀ ⊆ U from
    union_subset inter_subset_left inter_subset_left)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(common U v⁻¹ ∩ common U w₀).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp hz
  obtain ⟨a,ha,he⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨b,hb,hf⟩ := mem_image.mp (mem_inter.mp hb).2
  refine mem_div.mpr ⟨a,ha,b,hb,?_⟩
  rw [div_eq_iff_eq_mul, mul_assoc, hf, ←he, mul_inv_cancel_left]

theorem card_small : (U/U).card + 4 < 2*U.card := by
  let R := U ×ˢ U
  let f : G×G → G := fun p => p.1 / p.2
  have ht (v : G) (hv : v∈U/U) :
      U.card + 6 ≤ 2*(R.filter (fun p => f p = v)).card := by
    refine (hs₀.large hv).trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun z => (z,z/v))
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_inter.mp hz
      obtain ⟨y,hy,he⟩ := mem_image.mp hb
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,by dsimp;rw [←he,mul_div_cancel_left];exact hy⟩,?_⟩
      dsimp [f]
      rw [div_div_cancel]
    intro x _ y _ h
    exact congrArg Prod.fst h
  have hh := sum_le_sum ht
  rw [sum_const, smul_eq_mul, ←mul_sum, sum_card_fiberwise_eq_card_filter R (U/U) f] at hh
  have hu := hh.trans (Nat.mul_le_mul_left _ (card_filter_le ..))
  rw [show R.card = U.card*U.card from card_product ..] at hu
  have hn := hs₀.size
  by_contra! h
  have hn' : 4≤U.card := by omega
  nlinarith [Nat.mul_le_mul_right (U.card+6) h]

theorem labels (ho : ∀ x : G, (U.filter (fun y => y*y=x)).card ≤ 4) : U/U ⊆ D := by
  intro p hp
  let Y := U.image (p/·)
  have hx : U ∪ Y ⊆ U/U := by
    refine union_subset (fun _ hv => hs₀.quotient hv) (image_subset_iff.mpr ?_)
    intro u hu
    rw [div_eq_mul_inv p u]
    exact hs₀.mul hp (inv (hs₀.quotient hu))
  have ht : Y.card=U.card := by
    apply card_image_of_injective
    exact fun _ _ he => inv_injective (mul_left_cancel (show p*_ = p*_ from
      by simpa only [div_eq_mul_inv] using he))
  have := card_inter_add_card_union U Y
  have := card_le_card hx
  have := hs₀.card_small
  by_contra hz
  have hsub : U ∩ Y ⊆ U.filter (fun y => y*y=p) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_inter.mp hy
    obtain ⟨x,hx,he⟩ := mem_image.mp hb
    have he' : y*x=p := by rw [←he,div_mul_cancel]
    have he'' : x=y := by
      by_contra hne
      exact hz (he' ▸ hs₀.cross y ha x hx (Ne.symm hne))
    exact mem_filter.mpr ⟨ha,by rw [he''] at he';exact he'⟩
  have := (card_le_card hsub).trans (ho p)
  omega

end Small

end Directions.BandGap.Lift.Drop.Gram.Window
