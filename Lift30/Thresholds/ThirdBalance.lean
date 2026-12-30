/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdSlack
/-!
# Transport by endpoint ratios and the central product layer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


theorem fixed_mul (hu : UnitSet X) (he : (X*M).card=M.card)
    (ha : a∈X) (hb : b∈X) (hx : x∈M) : a/b*x∈M := by
  have h₁ := unit_ne (hu _ hb)
  have ht : a*x∈X*M := mul_mem_mul ha hx
  rw [translate hb h₁ he] at ht
  obtain ⟨z,hz,ht⟩ := mem_image.mp ht
  rwa [div_mul_eq_mul_div,←ht,mul_div_cancel_left₀ _ h₁]

theorem power_fix (hu : UnitSet X) (hg : g≠0) (hs : ∀ x∈X, g*x∈X) : g^X.card=1 := by
  have hi : Function.Injective (g*·) := fun _ _ => mul_left_cancel₀ hg
  have he : X.image (g*·)=X := eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (by rw [card_image_of_injective _ hi])
  have hp : (∏ x∈X, x)≠0 := prod_ne_zero_iff.mpr fun x hx => unit_ne (hu x hx)
  apply mul_right_cancel₀ hp
  calc
    g^X.card * ∏ x∈X, x = ∏ x∈X, g*x := by rw [prod_mul_distrib,prod_const]
    _ = ∏ x∈X.image (g*·), x := by rw [prod_image hi.injOn]
    _ = 1 * ∏ x∈X, x := by rw [he,one_mul]

namespace Tight
variable (o : Tight P A M B α β)
include o

theorem fix (ha : a∈A*B) (hb : b∈A*B) (hx : x∈M) : a/b*x∈M := by
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp ha
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hb
  rw [mul_div_mul_comm,mul_assoc]
  exact fixed_mul o.unA o.fixedA hc hp (fixed_mul o.unB o.fixedB hd hq hx)

theorem fix_cell (ha : a∈A*B) (hb : b∈A*B) (hx : x∈cell M γ) : a/b*x∈cell M γ := by
  obtain ⟨hx,hx'⟩ := mem_cell.mp hx
  have h₁ := unit_product o.unA o.unB _ ha
  have h₂ := unit_product o.unA o.unB _ hb
  refine mem_cell.mpr ⟨o.fix ha hb hx,?_⟩
  rw [phase_mul (by rw [norm_div,h₁,h₂,div_one]) (o.unM _ hx),
    phase_div h₁ h₂,o.third ha,o.third hb,sub_self,zero_add,hx']

theorem cross_pos : 0<(A*B).card := by
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  exact card_pos.mpr ⟨_,mul_mem_mul ha hb⟩

theorem cell_lower (hx : x∈cell M γ) : (A*B).card≤(cell M γ).card := by
  obtain ⟨b,hb⟩ := card_pos.mp o.cross_pos
  have h₁ := unit_ne (unit_product o.unA o.unB _ hb)
  have h₂ := unit_ne (o.unM _ (mem_cell.mp hx).1)
  have hf : Function.Injective (fun a => a/b*x) :=
    fun _ _ he => div_left_inj₀ h₁ |>.mp (mul_right_cancel₀ h₂ he)
  have hs : (A*B).image (fun a => a/b*x) ⊆ cell M γ :=
    image_subset_iff.mpr (fun _ ha => o.fix_cell ha hb hx)
  have := card_le_card hs
  rwa [card_image_of_injective _ hf] at this

theorem factor (ha : a∈A) (hb : b∈B) (hx : x∈M) (hy : y∈M) (hne : x≠y) :
    (∃ z∈M,x*y=a*z) ∨ x*y∈A*B ∨ (∃ z∈M,x*y=b*z) := by
  have he := included o.unit (o.subM hx) (o.subM hy) hne
  rw [o.exactRows,Rows.fan] at he
  simp only [mem_union] at he
  rcases he with (((h|h)|h)|h)|h
  · have := o.first h
    rw [phase_mul (o.unM _ hx) (o.unM _ hy)] at this
    linarith [(o.mid _ hx).1,(o.mid _ hy).1]
  · rw [translate ha (unit_ne (o.unA _ ha)) o.fixedA] at h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    exact .inl ⟨z,hz,he.symm⟩
  · exact .inr (.inl h)
  · rw [translate hb (unit_ne (o.unB _ hb)) o.fixedB] at h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    exact .inr (.inr ⟨z,hz,he.symm⟩)
  have := o.fifth h
  rw [phase_mul (o.unM _ hx) (o.unM _ hy)] at this
  linarith [(o.mid _ hx).2,(o.mid _ hy).2]

theorem central (hx : x∈M) (hy : y∈M) (hd : φ x<φ y)
    (hl : ∀ z∈M,φ x≤φ z) (hr : ∀ z∈M,φ z≤φ y) : x*y∈A*B := by
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  rcases o.factor ha hb hx hy (fun e => hd.ne (congrArg φ e))
      with ⟨z,hz,he⟩|h|⟨z,hz,he⟩
  · have hh := congrArg φ he
    rw [phase_mul (o.unM _ hx) (o.unM _ hy),phase_mul (o.unA _ ha) (o.unM _ hz),o.low _ ha] at hh
    linarith [(o.mid _ hx).1,hr _ hz]
  · exact h
  have hh := congrArg φ he
  rw [phase_mul (o.unM _ hx) (o.unM _ hy),phase_mul (o.unB _ hb) (o.unM _ hz),o.high _ hb] at hh
  linarith [(o.mid _ hy).2,hl _ hz]

theorem top_card (hx : x∈M) (hy : y∈M) (hd : φ x<φ y)
    (hl : ∀ z∈M,φ x≤φ z) (hr : ∀ z∈M,φ z≤φ y) :
    (cell M (φ y)).card=(A*B).card := by
  have hs : (cell M (φ y)).image (x*·) ⊆ A*B := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_cell.mp hz
    exact o.central hx hz (hz'.symm ▸ hd) hl (by rw [hz'];exact hr)
  have hi := card_le_card hs
  rw [card_image_of_injective _ (show Function.Injective (x*·) from
    fun _ _ => mul_left_cancel₀ (unit_ne (o.unM _ hx)))] at hi
  exact le_antisymm hi (o.cell_lower (mem_cell.mpr ⟨hy,rfl⟩))

theorem cross_power (hx : x∈M) (hy : y∈M) (hd : φ x<φ y)
    (hl : ∀ z∈M,φ x≤φ z) (hr : ∀ z∈M,φ z≤φ y) (ha : a∈A*B) (hb : b∈A*B) :
    a^(A*B).card=b^(A*B).card := by
  have h₁ := unit_ne (unit_product o.unA o.unB _ ha)
  have h₂ := unit_ne (unit_product o.unA o.unB _ hb)
  have hf := power_fix (X:=cell M (φ y)) (fun _ hz => o.unM _ (mem_cell.mp hz).1)
    (div_ne_zero h₁ h₂) (fun _ hz => o.fix_cell ha hb hz)
  rwa [o.top_card hx hy hd hl hr,div_pow,div_eq_one_iff_eq (pow_ne_zero _ h₂)] at hf

end Tight

end Directions.BandGap.Lift.Drop.Gram.Three
