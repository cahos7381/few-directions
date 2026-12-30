module

public import Addenda.Limits.ParcelOpposite

/-!
# A vanishing divided difference when cross directions are too few
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}

def covers (S : Finset ι) (x y z : ι → ℂ) (E : Finset ℂ) :=
  ∀ i∈S, ∀ j∈S, z i≠z j → Gauge.slope x y i j ∈ E

theorem covers.map (h : covers S x y z E) (f : ℂ → ℂ) :
    covers S x y (fun i => f (z i)) E :=
  fun i hi j hj he => h i hi j hj (ne_of_apply_ne f he)

def mix (S : Finset ι) (x y z : ι → ℂ) := ∑ i∈S, C (z i) * weight S x y i

def diff (S : Finset ι) (x z : ι → ℂ) := ∑ i∈S, z i * (denom S x i)⁻¹

theorem Clean.mix_degree (h : Clean S x y) (z : ι → ℂ) :
    (mix S x y z).natDegree ≤ slack S x y :=
  natDegree_sum_le_of_forall_le S _ (fun _ hi =>
    (natDegree_C_mul_le ..).trans (h.weight_degree hi).le)

theorem Clean.mix_coeff (h : Clean S x y) (z : ι → ℂ) :
    (mix S x y z).coeff (slack S x y) = diff S x z := by
  rw [mix,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,h.top hi]

theorem Clean.mix_cancel (h : Clean S x y) (hc : covers S x y z E)
    (ht : t∈dirs S x y \ E) : (mix S x y z).eval t = 0 := by
  obtain ⟨ht,ht'⟩ := mem_sdiff.mp ht
  have hs (i) (hi : t∉seen S x y i) : z i * (weight S x y i).eval t=0 := by
    rw [weight,eval_mul,node.mpr (show t∈missing S x y i from mem_sdiff.mpr ⟨ht,hi⟩),
      mul_zero,mul_zero]
  simp only [mix,eval_finsetSum,eval_mul,eval_C]
  apply sum_involution (fun i _ => mate S x y i t)
  · intro i hi
    by_cases he : t∈seen S x y i
    · obtain ⟨hj,hs⟩ := mate_hit he
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      have hz : z i = z (mate S x y i t) :=
        by_contra fun hh => ht' (hs ▸ hc i hi _ hj hh)
      rw [hz,h.opposite hi hj hn.symm hs,mul_neg,neg_add_cancel]
    rw [mate,dite_eq_right he,hs i he,add_zero]
  · intro i _ hn
    have he : t∈seen S x y i := by_contra fun he => hn (hs i he)
    exact (mem_erase.mp (mate_hit he).1).1
  · exact fun i hi => mate_mem hi x y t
  · exact fun i hi => h.mate_inv hi t

theorem Clean.few (h : Clean S x y) (hc : covers S x y z E)
    (he : E.card+1<S.card) : diff S x z = 0 := by
  have hdeg : (mix S x y z).natDegree < (dirs S x y \ E).card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
    have hu := card_le_card (h.seen_sub hi)
    rw [h.seen_card hi] at hu
    apply (h.mix_degree z).trans_lt
    have hv := card_le_card_sdiff_add_card (s:=dirs S x y) (t:=E)
    unfold slack
    omega
  have hh := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (mix S x y z)
    (f:=fun a : ↥(dirs S x y \ E) => (a:ℂ)) Subtype.val_injective
    (fun a => h.mix_cancel hc a.property) (by simpa using hdeg)
  rw [← h.mix_coeff z,hh,coeff_zero]

theorem Clean.cross (h : Clean S x y) (hc : covers S x y z E) (hd : diff S x z≠0) :
    S.card ≤ E.card+1 :=
  le_of_not_gt fun he => hd (h.few hc he)

end Parcel

end Directions
