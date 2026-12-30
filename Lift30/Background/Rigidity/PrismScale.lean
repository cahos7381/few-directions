module

public import Lift30.Background.Rigidity.PrismMirror

/-!
# Normalizing the missing pair and returning from a cut to a geometric point set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def shift (x : ℂ) (S : Finset ℂ) := S.image (x*·)

theorem mem_shift : z∈shift x S ↔ ∃ y∈S, x*y=z := mem_image

theorem shift_size (hx : x≠0) (S) : (shift x S).card=S.card :=
  card_image_of_injective _ (mul_right_injective₀ hx)

theorem shift_comp (x y : ℂ) (S) : shift x (shift y S)=shift (x*y) S := by
  simp [shift,image_image,Function.comp_def,mul_assoc]

theorem shift_one (S : Finset ℂ) : shift 1 S=S := by simp [shift]

theorem shift_rotate (hx : x≠0) (S) : shift x S=S.image (Symmetry.rotation x) :=
  image_congr fun y _ => (Symmetry.rotation_apply hx y).symm

theorem shift_lines (hx : x≠0) (S) : (lines (shift x S)).card=(lines S).card := by
  rw [shift_rotate hx,card_lines,card_codes_affine,←card_lines]

theorem shift_roots (hp : 0<N) (hx : x∈roots N) (hs : S⊆roots N) :
    shift x S⊆roots N := image_subset_iff.mpr fun _ hy => mul_mem_roots hp hx (hs hy)

theorem cut_gap (hp : 0<N) (f : Cut S N δ) : ({1,δ} : Finset ℂ)⊆absent S N := by
  have hu : UnitSet S := fun _ hx => roots_unit hp (f.sub hx)
  intro z hz
  rw [mem_insert,mem_singleton] at hz
  refine mem_sdiff.mpr ⟨hz.elim (fun h => h.symm ▸ one_mem_roots hp)
    (fun h => h.symm ▸ f.second),?_⟩
  intro h
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := (mem_products hu).mp h
  exact hn (f.forbid _ hx _ hy hz)

theorem cut_border (hp : 2<N) (f : Cut S N δ) : Border S N := by
  have hh : 0<N := by omega
  have hl := card_le_card (cut_gap hh f)
  rw [card_pair f.ne.symm] at hl
  have hm := (mem_sdiff.mp (cut_gap hh f (mem_insert_self ..))).2
  have ht := lower_products (fun _ hx => roots_unit hh (f.sub hx)) f.one hm
  rw [prod_card,←card_lines] at ht
  have := gap_size hh f.sub
  have := f.size
  exact ⟨hp,f.sub,f.size,by omega⟩

theorem cut_gaps (hp : 2<N) (f : Cut S N δ) : absent S N={1,δ} := by
  symm
  apply eq_of_subset_of_card_le (cut_gap (by omega) f)
  rw [(cut_border hp f).two,card_pair f.ne.symm]

theorem Border.scale (e : Border S N) (hx : x∈S) (ha : x*x∈absent S N)
    (hb : b∈absent S N) (hd : x*x≠b) : Cut (shift x⁻¹ S) N (b/(x*x)) := by
  have hn := unit_ne (e.unit _ hx)
  have hs := e.sub hx
  refine ⟨shift_roots e.pos (inv_mem_roots e.pos hs) e.sub,
    by rw [shift_size (inv_ne_zero hn),e.size],mem_shift.mpr ⟨x,hx,inv_mul_cancel₀ hn⟩,
    div_root e.pos (mem_sdiff.mp hb).1 (mem_sdiff.mp ha).1,
    fun he => hd ((div_eq_one_iff_eq (mul_ne_zero hn hn)).mp he).symm,?_⟩
  intro u hu v hv he
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_shift.mp hv
  rw [mul_mul_mul_comm,←mul_inv,inv_mul_eq_div] at he
  have hm : y*z∈absent S N := by
    rcases he with h|h
    · rwa [(div_eq_one_iff_eq (mul_ne_zero hn hn)).mp h]
    rwa [(div_left_inj₀ (mul_ne_zero hn hn)).mp h]
  rw [e.equal hy hz hm]

end Turn.Rim

end Directions
