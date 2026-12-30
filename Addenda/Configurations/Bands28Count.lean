module

public import Addenda.Configurations.Bands28Catalogue

/-!
# An exponential bound for the number of exact phase choices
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

variable {W : Finset ℂ} {B : Finset (Finset ℂ)}

/-- If we retain an entire solution, any larger set introduces a forbidden
pair. This includes the possibility of a forbidden square. -/
theorem forbidden (hu : UnitSet W) (hr : RigidChoice T)
    (s : Solution X T) (hs : X⊆W) (hl : X.card<W.card) :
    ∃ a∈W, ∃ b∈W, a*b∉T := by
  by_contra! h
  have he : W*W=T := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      exact h x hx y hy
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (s.labels.symm.subset hz)
    exact mul_mem_mul (hs hx) (hs hy)
  have hs' := s.width
  have ht := phase_bound hu (by rwa [he]) (by rw [he];omega)
  rw [he] at ht
  omega

/-- Branch on a forbidden pair by dropping one endpoint. Each branch
shrinks the available set by one, until at most one solution remains. -/
theorem count_inside (hr : RigidChoice T) (ht : 2*k=T.card+1)
    (hu : UnitSet W) (hb : ∀ X∈B, Solution X T ∧ X⊆W) :
    B.card ≤ 2^(W.card-k) := by
  induction W using Finset.strongInductionOn generalizing B with
  | _ W ih =>
    by_cases he : B.Nonempty
    · obtain ⟨X,hx⟩ := he
      obtain ⟨s,hs⟩ := hb X hx
      have hw := s.width
      by_cases hl : W.card≤k
      · have hsub : B⊆{W} := by
          intro Y hy
          have ht' := (hb _ hy).1.width
          exact mem_singleton.mpr (eq_of_subset_of_card_le (hb _ hy).2 (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton];exact Nat.one_le_pow _ _ (by decide))
      obtain ⟨a,ha,b,hb',hbad⟩ := forbidden hu hr s hs (by omega)
      let f := fun x : ℂ => B.filter fun Y => x∉Y
      have hsub : B⊆f a ∪ f b := by
        intro Y hy
        by_cases ha' : a∈Y
        · exact mem_union_right _ (mem_filter.mpr ⟨hy,fun h =>
            hbad ((hb _ hy).1.labels.subset (mul_mem_mul ha' h))⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hy,ha'⟩)
      have aux (x : ℂ) (hx : x∈W) : (f x).card≤2^(W.card-1-k) := by
        rw [←card_erase_of_mem hx]
        apply ih _ (erase_ssubset hx) (fun z hz => hu _ (mem_erase.mp hz).2)
        intro Y hy
        obtain ⟨hY,hy'⟩ := mem_filter.mp hy
        exact ⟨(hb _ hY).1,fun z hz => mem_erase.mpr ⟨fun he => hy' (he ▸ hz),(hb _ hY).2 hz⟩⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (aux a ha) (aux b hb')).trans ?_))
      rw [←mul_two,←pow_succ,show W.card-1-k+1=W.card-k by omega]
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

theorem anchored (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hx : x∈Phase.lift 2 T) :
    ((catalogue T).filter fun X => x∈X).card≤2^(T.card-k) := by
  have hx' := ht.lifted (by decide : 0<2) x hx
  have hu := unit_shift (show ‖x⁻¹‖=1 by rw [norm_inv,hx',inv_one]) ht
  rw [←shift_size (inv_ne_zero (unit_ne hx')) (S:=T)]
  apply count_inside hr hk hu
  intro X hX
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  have hs := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp h₁
  exact ⟨hs,fun y hy => mem_shift.mpr
    ⟨_,hs.labels.subset (mul_mem_mul h₂ hy),inv_mul_cancel_left₀ (unit_ne hx') _⟩⟩

theorem incidence_count (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1) :
    (catalogue T).card*k ≤ 2*T.card*2^(T.card-k) := by
  let D := Phase.lift 2 T
  let C := catalogue T
  have he (X : Finset ℂ) (hx : X∈C) :
      ∑ x∈D, (if x∈X then 1 else 0 : ℕ)=k := by
    have ⟨hs,hc⟩ : X⊆D ∧ X.card=(T.card+1)/2 := mem_powersetCard.mp (mem_filter.mp hx).1
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one]
    exact hc.trans (by omega)
  have hf (x : ℂ) (hx : x∈D) :
      ∑ X∈C, (if x∈X then 1 else 0 : ℕ) ≤ 2^(T.card-k) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact anchored ht hr hk hx
  have hg := sum_le_sum hf
  rw [sum_comm,sum_congr rfl he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show D.card=2*T.card by unfold D;rw [card_lift (by decide : 0<2) ht,mul_comm]] at hg
  exact hg

theorem count_bound (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1) :
    (catalogue T).card < 2^(k+1) := by
  have he := incidence_count ht hr hk
  have hp : 0<k := by omega
  rw [show T.card-k=k-1 by omega] at he
  apply Nat.lt_of_mul_lt_mul_right
  refine lt_of_le_of_lt he ?_
  rw [show k+1=(k-1)+2 by omega,pow_add,mul_assoc (2^(k-1)),mul_comm (2^(k-1)) (2^2*k)]
  exact Nat.mul_lt_mul_of_pos_right (by norm_num;omega) (by positivity)

end Bands
end Directions
