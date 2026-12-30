/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixTrace

/-!
# The support of a prime conductor with at least eleven residues
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {p n : ℕ} {r : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}
namespace Layer
variable (d : Layer T X p n r)

def active := (range p).filter fun j => d.sums j≠0

theorem mem_active {i} : i∈d.active ↔ i<p ∧ d.sums i≠0 := by rw [active,mem_filter,mem_range]

theorem active_le : d.active.card≤6 := by
  have hsub : d.active ⊆ T.image d.digit := by
    intro i hi
    by_contra h
    have ht : d.block i=∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact h (mem_image.mpr ⟨j,(d.mem.mp hj).1,(d.mem.mp hj).2⟩)
    exact (d.mem_active.mp hi).2 (by rw [Digits.sums,ht,sum_empty])
  exact (card_le_card hsub).trans (card_image_le.trans d.bad.card)

theorem energy :
    (p:ℂ)*(∑ i∈d.active,d.sums i*conj (d.sums i))=
      (∑ i∈d.active,d.sums i)*conj (∑ i∈d.active,d.sums i)+2*p := by
  have hp := d.prime
  have hs (k) (hk : 0<k) (hkp : k<p) :
      wave p r d.sums k*conj (wave p r d.sums k)=2-r^k-conj (r^k) := by
    obtain ⟨σ,hσ,he⟩ := wave_map hp d.pos d.co d.phase.pow_eq_one
      (u:=d.sums) (fun i _ => d.inside d.pos i) hk hkp
    rw [he,←d.sum_eq,←map_conj d.bad.pos (within d.bad.pos d.bad.roots),
      ←map_mul,d.bad.eq,complementary (root_unit d.bad.pos d.bad.phase),
      map_sub,map_sub,map_ofNat,map_conj d.bad.pos (mem_cyc d.bad.pos d.bad.phase),hσ]
  have ht (k) (hk : k∈range p) : wave p r d.sums k*conj (wave p r d.sums k) =
      (if k=0 then (∑ i∈range p,d.sums i)*conj (∑ i∈range p,d.sums i) else 0)
      +(2-r^k-conj (r^k)) := by
    split
    · rename_i h
      subst k
      simp [wave]
      ring
    rename_i h
    rw [zero_add,hs k (Nat.pos_of_ne_zero h) (mem_range.mp hk)]
  have ha : ∑ i∈d.active,d.sums i*conj (d.sums i)=
      ∑ i∈range p,d.sums i*conj (d.sums i) :=
    sum_filter_of_ne (fun _ _ he h => he (by rw [h,zero_mul]))
  have hb : ∑ i∈d.active,d.sums i=∑ i∈range p,d.sums i := sum_filter_ne_zero _
  rw [ha,hb,←parseval hp.pos d.phase,sum_congr rfl ht,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,←map_sum,geom d.phase.pow_eq_one (d.phase.ne_one hp.one_lt),
    map_zero,sub_zero,sub_zero,sum_const,card_range,nsmul_eq_mul]
  simp [hp.pos,mul_comm]

theorem energy_real (σ : ℂ ≃+* ℂ) :
    (p:ℝ)*(∑ i∈d.active, ‖σ (d.sums i)‖^2)=
      ‖∑ i∈d.active,σ (d.sums i)‖^2 + 2*p := by
  apply Complex.ofReal_injective
  have h := congrArg σ d.energy
  have hm : (∑ i∈d.active,d.sums i)∈cyc n := sum_mem (fun i _ => d.inside d.pos i)
  rw [map_mul,map_sum,map_natCast,map_add,sq_map d.pos hm,map_mul,map_ofNat,map_natCast,map_sum] at h
  simp only [ofReal_mul,ofReal_add,ofReal_sum,ofReal_natCast,ofReal_ofNat]
  rw [←h]
  congr 1
  exact sum_congr rfl fun i _ => (sq_map d.pos (d.inside d.pos i) σ).symm

theorem sparse (hh : 11≤p) : d.active.card≤2 := by
  let A := d.active
  have ht : A.card≤6 := d.active_le
  by_contra! h
  change 2<A.card at h
  obtain ⟨σ,hσ⟩ := energy_large (T:=A) (X:=d.sums)
    (fun i _ => d.integer d.pos i) (fun i hi => (d.mem_active.mp hi).2)
  let S := ∑ i∈A, ‖σ (d.sums i)‖^2
  have hq : ‖∑ i∈A,σ (d.sums i)‖^2≤(A.card:ℝ)*S := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A (fun i => σ (d.sums i))) 2).trans
    simpa [S] using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => ‖σ (d.sums i)‖)
  have he : (p:ℝ)*S=‖∑ i∈A,σ (d.sums i)‖^2+2*p := d.energy_real σ
  have hp : (11:ℝ)≤p := by exact_mod_cast hh
  have hl : (3:ℝ)≤A.card := by exact_mod_cast h
  have hu : (A.card:ℝ)≤6 := by exact_mod_cast ht
  change (A.card:ℝ)≤S at hσ
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ)
    (show 0≤(p:ℝ)-A.card by linarith),mul_nonneg (sub_nonneg.mpr hl)
    (show 0≤(p:ℝ)-A.card-3 by linarith)]

end Layer
end Six
end Fu

end Directions.BandGap.Lift
