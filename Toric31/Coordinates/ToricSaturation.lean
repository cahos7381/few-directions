/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates
public import Toric31.Growth.CGKhovLattice
public import Toric31.Growth.CGShapeTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Toric coordinates and the cardinality of the phase saturation. -/

namespace ComplexGap

namespace Toric

open Label
open scoped Pointwise Topology

variable {L : Finset ℂ} {d f m n : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}

open Shape

theorem mono_injective (hq : AlgebraicIndependent ℚ q) : Function.Injective (mono q) := by
  intro a b h
  let E : Finset (Grid d) := {a,b}
  let u : E → Grid d := Subtype.val
  have hu := Label.independent hq (u:=u) Subtype.val_injective
  have he : (⟨a,by simp [E]⟩ : E)=⟨b,by simp [E]⟩ := hu.injective h
  exact congrArg Subtype.val he

theorem mono_multiple (hq : AlgebraicIndependent ℚ q) (a : Grid d) (n : ℕ) :
    mono q (n • a)=mono q a ^ n := by
  induction n with
  | zero => simp [mono]
  | succ n ih => rw [succ_nsmul,mono_add hq,ih,pow_succ]

theorem mono_nonzero (hq : AlgebraicIndependent ℚ q) (a : Grid d) : mono q a≠0 := by
  apply prod_ne_zero_iff.mpr
  exact fun _ _ => zpow_ne_zero _ (base_ne hq _)

theorem phase_product_card (hq : AlgebraicIndependent ℚ q) (hf : 0<f) (X : Finset (Grid d)) :
    (phases f * (X.image (mono q))).card=f*X.card := by
  have hi : Set.InjOn (fun p : ℂ × ℂ => p.1*p.2) (↑(phases f) ×ˢ ↑(X.image (mono q))) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ h
    change x*y=x'*y' at h
    change y∈X.image (mono q) at hy
    change y'∈X.image (mono q) at hy'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy'
    have hh := congrArg (·^f) h
    simp only [mul_pow,(phase_iff hf).mp hx,(phase_iff hf).mp hx',one_mul,
      ←mono_multiple hq] at hh
    have he := mono_injective hq hh
    have hab : a=b := by
      funext i
      have hi := congrFun he i
      simp only [Pi.smul_apply,nsmul_eq_mul] at hi
      exact mul_left_cancel₀ (by positivity : (f:ℤ)≠0) hi
    subst b
    exact Prod.ext (mul_right_cancel₀ (mono_nonzero hq a) h) rfl
  rw [card_mul_iff.mpr hi,phase_card hf,card_image_of_injective _ (mono_injective hq)]

theorem phase_mul_phase (hf : 0<f) : phases f * phases f=phases f := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    rw [phase_iff hf,mul_pow,(phase_iff hf).mp hx,(phase_iff hf).mp hy,one_mul]
  intro hz
  exact Finset.mem_mul.mpr ⟨1,one_phase hf,z,hz,one_mul z⟩

theorem mono_sum (hq : AlgebraicIndependent ℚ q) (X Y : Finset (Grid d)) :
    (X+Y).image (mono q) = X.image (mono q) * Y.image (mono q) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
    rw [mono_add hq]
    exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  intro hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a+b,add_mem_add ha hb,mono_add hq a b⟩

theorem phase_fold (hf : 0<f) (X Y : Finset ℂ) :
    phases f * X * (phases f * Y)=phases f * (X*Y) := by
  rw [mul_mul_mul_comm,phase_mul_phase hf]

theorem Coordinates.base (h : Coordinates L q f B) :
    phases f * insert 1 L = phases f * B.image (mono q) := by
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

theorem Coordinates.saturation (h : Coordinates L q f B) (n : ℕ) :
    phases f * (insert 1 L)^n = phases f * (n • B).image (mono q) := by
  induction n with
  | zero => simp [mono,Finset.singleton_one]
  | succ n ih =>
    rw [pow_succ,succ_nsmul,mono_sum h.independent,←phase_fold h.pos,ih,h.base,phase_fold h.pos]

theorem Coordinates.saturation_card (h : Coordinates L q f B) (n : ℕ) :
    (phases f * (insert 1 L)^n).card=f*(n • B).card := by
  rw [h.saturation,phase_product_card h.independent h.pos]

end Toric

end ComplexGap

end Directions.Critical
