module

public import Addenda.Configurations.Bands28Loss

/-!
# Two selected phases with small overlap save an exponential factor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

variable {W H : Finset ℂ} {p q i j : ℕ}

theorem Solution.inside (s : Solution X T) (hx : x∈X) (hy : y∈X) :
    X⊆shift x⁻¹ (retain T (y/x)) := by
  have hn := unit_ne (s.unit _ hx)
  intro z hz
  refine mem_shift.mpr ⟨x*z,retain_at.mpr ⟨s.labels.subset (mul_mem_mul hx hz),?_⟩,
    inv_mul_cancel_left₀ hn _⟩
  rw [←mul_assoc,div_mul_cancel₀ _ hn]
  exact s.labels.subset (mul_mem_mul hy hz)

theorem pair_count (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hx : x∈Phase.lift 2 T) :
    ((catalogue T).filter fun X => x∈X ∧ y∈X).card≤2^((retain T (y/x)).card-k) := by
  have hx' := ht.lifted (by decide : 0<2) x hx
  have hu := unit_shift (show ‖x⁻¹‖=1 by rw [norm_inv,hx',inv_one])
    (show UnitSet (retain T (y/x)) from fun _ hz => ht _ (retain_at.mp hz).1)
  rw [←shift_size (inv_ne_zero (unit_ne hx')) (S:=retain T (y/x))]
  apply count_inside hr hk hu
  intro X hX
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hX
  have hs := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp h₁
  exact ⟨hs,hs.inside h₂ h₃⟩

theorem far (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hf : ¬SmallLoss T r) :
    (catalogue T).card ≤ (2*T.card)^2 * 2^(k-r) := by
  let D := Phase.lift 2 T
  let M := (D ×ˢ D).filter fun p => (retain T (p.2/p.1)).card+r<T.card
  let f := fun p : ℂ × ℂ => (catalogue T).filter fun X => p.1∈X ∧ p.2∈X
  have hs : catalogue T ⊆ M.biUnion f := by
    intro X hx
    have s := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hx
    have h := mt (short_loss (r:=r) s) hf
    push Not at h
    obtain ⟨a,ha,b,hb,he⟩ := h
    have hv : X⊆D := (mem_powersetCard.mp (mem_filter.mp hx).1).1
    exact mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨hv ha,hv hb⟩,he⟩,
      mem_filter.mpr ⟨hx,ha,hb⟩⟩
  have hc : M.card≤(2*T.card)^2 := by
    refine (card_filter_le ..).trans ?_
    unfold D
    rw [card_product,card_lift (by decide : 0<2) ht,mul_comm T.card,pow_two]
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  apply le_trans _ (Nat.mul_le_mul_right (2^(k-r)) hc)
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  exact (pair_count (y:=z.2) ht hr hk (mem_product.mp h₁).1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

end Bands
end Directions
