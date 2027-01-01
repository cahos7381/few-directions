/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Phase saturation in one algebraic and several free directions. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape

namespace Coordinates

variable (h : Coordinates L u q f B)

include h

theorem axis_ne (i : Fin (d+1)) : (Fin.cons u q : Fin (d+1) → ℂ) i≠0 := by
  cases i using Fin.cases with
  | zero => simpa using h.base_ne
  | succ i => simpa using (h.independent.transcendental i).ne_zero

theorem product_injective : Function.Injective (mono (Fin.cons u q)) :=
  mono_axis_inj h.base_ne h.infinite h.independent

theorem product_add (a b : Grid (d+1)) :
    mono (Fin.cons u q) (a+b)=mono (Fin.cons u q) a*mono (Fin.cons u q) b := by
  simp only [mono,Pi.add_apply,zpow_add₀ (h.axis_ne _),prod_mul_distrib]

theorem mono_multiple (a : Grid (d+1)) (n : ℕ) :
    mono (Fin.cons u q) (n • a)=mono (Fin.cons u q) a ^ n := by
  induction n with
  | zero => simp [mono]
  | succ n ih => rw [succ_nsmul,h.product_add,ih,pow_succ]

theorem mono_nonzero (a : Grid (d+1)) : mono (Fin.cons u q) a≠0 := by
  apply prod_ne_zero_iff.mpr
  exact fun _ _ => zpow_ne_zero _ (h.axis_ne _)

theorem phase_product_card (hf : 0<f) (X : Finset (Grid (d+1))) :
    (phases f * (X.image (mono (Fin.cons u q)))).card=f*X.card := by
  have hi : Set.InjOn (fun p : ℂ × ℂ => p.1*p.2) (↑(phases f) ×ˢ ↑(X.image (mono (Fin.cons u q)))) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ hmul
    change x*y=x'*y' at hmul
    change y∈X.image (mono (Fin.cons u q)) at hy
    change y'∈X.image (mono (Fin.cons u q)) at hy'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy'
    have hh := congrArg (·^f) hmul
    simp only [mul_pow,(phase_iff hf).mp hx,(phase_iff hf).mp hx',one_mul,
      ←h.mono_multiple] at hh
    have he := h.product_injective hh
    have hab : a=b := by
      funext i
      have hi := congrFun he i
      simp only [Pi.smul_apply,nsmul_eq_mul] at hi
      exact mul_left_cancel₀ (by positivity : (f:ℤ)≠0) hi
    subst b
    exact Prod.ext (mul_right_cancel₀ (h.mono_nonzero a) hmul) rfl
  rw [card_mul_iff.mpr hi,phase_card hf,card_image_of_injective _ (h.product_injective)]

theorem mono_sum (X Y : Finset (Grid (d+1))) :
    (X+Y).image (mono (Fin.cons u q)) = X.image (mono (Fin.cons u q)) * Y.image (mono (Fin.cons u q)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
    rw [h.product_add]
    exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  intro hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a+b,add_mem_add ha hb,h.product_add a b⟩

theorem base :
    phases f * insert 1 L = phases f * B.image (mono (Fin.cons u q)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    rcases mem_insert.mp hy with rfl|hy
    · exact Finset.mem_mul.mpr ⟨x,hx,_,mem_image_of_mem _ h.origin,by simp [mono]⟩
    obtain ⟨b,hb,τ,hτ,rfl⟩ := h.cover y hy
    refine Finset.mem_mul.mpr ⟨x*τ,?_,_,mem_image_of_mem _ hb,mul_assoc ..⟩
    rw [phase_iff h.pos,mul_pow,(phase_iff h.pos).mp hx,hτ,one_mul]
  intro hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,τ,hτ,he⟩ := h.realized b hb
  have ht := (phase_iff h.pos).mpr hτ
  refine Finset.mem_mul.mpr ⟨x/τ,div_phase h.pos hx ht,u,mem_insert_of_mem hu,?_⟩
  rw [he,←mul_assoc,div_mul_cancel₀ _ (phase_ne h.pos ht)]

theorem saturation (n : ℕ) :
    phases f * (insert 1 L)^n = phases f * (n • B).image (mono (Fin.cons u q)) := by
  induction n with
  | zero => simp [mono,Finset.singleton_one]
  | succ n ih =>
    rw [pow_succ,succ_nsmul,h.mono_sum,←Toric.phase_fold h.pos,ih,h.base,Toric.phase_fold h.pos]

theorem saturation_card (n : ℕ) :
    (phases f * (insert 1 L)^n).card=f*(n • B).card := by
  rw [h.saturation,h.phase_product_card h.pos]

end Coordinates

end Mixed

end ComplexGap

end Directions.Critical
