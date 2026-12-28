module

public import Directions.Conic.PetalWidth

/-!
# Passing from the coset run to a set of regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


/-- k regular h-gons rotated by consecutive powers of g. -/
def layers (g : ℂ) (h k : ℕ) := arc g k * roots h

theorem mem_layers : p∈layers g h k ↔ ∃ i<k, ∃ u∈roots h, g^i*u=p := by
  simp only [layers,mem_mul,mem_arc]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,u,hu,rfl⟩
    exact ⟨_,hi,u,hu,rfl⟩
  rintro ⟨i,hi,u,hu,rfl⟩
  exact ⟨_,⟨_,hi,rfl⟩,u,hu,rfl⟩

theorem layers_unit (hh : 0<h) (hg : ‖g‖=1) : UnitSet (layers g h k) := by
  intro z hz
  obtain ⟨i,-,u,hu,rfl⟩ := mem_layers.mp hz
  rw [norm_mul,norm_pow,hg,one_pow,one_mul,roots_unit hh hu]

theorem layers_roots (hk : 0<k) : roots h⊆layers g h k := by
  intro q hq
  exact mem_layers.mpr ⟨0,hk,_,hq,by simp⟩

theorem layers_gen (hk : 2≤k) (hh : 0<h) : g∈layers g h k :=
  mem_layers.mpr ⟨1,hk,1,one_mem_roots hh,by simp⟩

theorem layers_sub (hh : 0<h) (hm : 0<m) (hd : h∣m) (hg : g^m=1) :
    layers g h k⊆roots m := by
  intro z hz
  obtain ⟨i,-,u,hu,rfl⟩ := mem_layers.mp hz
  apply mul_mem_roots hm (power_root hm hg _)
  obtain ⟨j,rfl⟩ := hd
  rw [mem_roots hm,pow_mul,(mem_roots hh).mp hu,one_pow]

theorem layers_order (hn : 5≤P.card) (hh : 0<h) (hk : 2≤k) (hg : ‖g‖=1)
    (he : P.image F=layers g h k) (hm : 0<m) :
    FitsOrder P m ↔ h∣m ∧ g^m=1 := by
  refine ⟨fun hf => ?_,fun ⟨hd,hw⟩ => ⟨F,he.subset.trans (layers_sub hh hm hd hw)⟩⟩
  have hu : UnitSet (P.image F) := by rw [he];exact layers_unit hh hg
  have h₁ : 1∈P.image F := he.symm.subset (layers_roots (by omega) (one_mem_roots hh))
  have hs := hf.normal hm hn hu h₁
  rw [he] at hs
  refine ⟨?_,(mem_roots hm).mp (hs (layers_gen hk hh))⟩
  have hp : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/h)) h := isPrimitiveRoot_exp _ hh.ne'
  exact hp.dvd_of_pow_eq_one _ ((mem_roots hm).mp
    (hs (layers_roots (by omega) ((mem_roots hh).mpr hp.pow_eq_one))))

theorem normalize_block (hh : IsFiniteSubgroup H) (x d : ℂˣ) (k : ℕ) :
    (coords (block H x d k)).image (multiplyBy (x : ℂ)⁻¹ (inv_ne_zero x.ne_zero)) =
      layers d H.card k := by
  ext z
  rw [mem_image,mem_layers]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,ht⟩ := mem_block.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp ht
    refine ⟨i,hi,_,hh.coords_eq_roots.subset (mem_coords.mpr hy),?_⟩
    change _=(x:ℂ)⁻¹ * _
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,mul_comm _ (x:ℂ),mul_assoc,
      inv_mul_cancel_left₀ x.ne_zero]
  rintro ⟨i,hi,u,hu,rfl⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hh.coords_eq_roots.symm.subset hu)
  refine ⟨_,mem_coords.mpr (mem_block.mpr ⟨_,hi,mem_translate hy⟩),?_⟩
  change (x:ℂ)⁻¹ * _=_
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,mul_comm _ (x:ℂ),mul_assoc,
    inv_mul_cancel_left₀ x.ne_zero]

end Turn.Petals

end Directions
