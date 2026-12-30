module

public import Addenda.Limits.ParcelContinuity

/-!
# A polynomial flat within each limiting cluster gives a stable divided difference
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
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ}

def flat (S : Finset ι) (z : ι → ℂ) (p : ℂ[X]) :=
  ∀ A ⊆ S, ∀ a : ℂ, (∀ i∈A, z i=a) → (X-C a)^A.card ∣ p-C (p.eval a)

theorem flat.subset (h : flat S z p) (hs : A ⊆ S) : flat A z p :=
  fun B hb => h B (hb.trans hs)

theorem Approach.vanish (h : Approach S w z F) (he : ∀ i∈S, z i=a)
    (hp : (X-C a)^S.card ∣ p) : Tendsto (values S p w) F (𝓝 0) := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · unfold values
      simpa [diff] using (tendsto_const_nhds (f:=F) (x:=(0:ℂ)))
    obtain ⟨q,rfl⟩ := hp
    let r := (X-C a)^(S.erase i).card*q
    have hh : (X-C a)^S.card*q = (X-C a)*r := by
      unfold r
      rw [←mul_assoc,←pow_succ',card_erase_add_one hi]
    have hb := ih (S.erase i) (erase_ssubset hi) (p:=r)
      (h.subset (erase_subset i S)) (fun j hj => he j (mem_erase.mp hj).2)
      (dvd_mul_right _ _)
    obtain ⟨c,hc⟩ := converges r h
    have ht := h.mul_linear hi hc hb a
    rw [he i hi,sub_self,zero_mul,add_zero] at ht
    rwa [hh]

def error (S : Finset ι) (w : α → ι → ℂ) (z : ι → ℂ) (p : ℂ[X]) (u : α) :=
  diff S (w u) (fun i => p.eval (w u i) - p.eval (z i))

theorem Approach.stable (h : Approach S w z F) (hp : flat S z p) :
    Tendsto (error S w z p) F (𝓝 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hh : holds S z
    · obtain ⟨i,hi,j,hj,hne⟩ := hh
      have hi' := ih (S.erase i) (erase_ssubset hi)
        (h.subset (erase_subset i S)) (hp.subset (erase_subset i S))
      have hj' := ih (S.erase j) (erase_ssubset hj)
        (h.subset (erase_subset j S)) (hp.subset (erase_subset j S))
      have ht := (hj'.sub hi').div ((h.tend i hi).sub (h.tend j hj)) (sub_ne_zero.mpr hne)
      rw [sub_zero,zero_div] at ht
      apply ht.congr'
      filter_upwards [h.sep] with u hu
      exact (diff_split hu hi hj (ne_of_apply_ne z hne) _).symm
    have he : ∃ a : ℂ, ∀ i∈S, z i=a := by
      rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · exact ⟨0,by simp⟩
      exact ⟨z i,fun j hj => by_contra fun he => hh ⟨j,hj,i,hi,he⟩⟩
    obtain ⟨a,ha⟩ := he
    apply (h.vanish ha (hp S (Subset.refl _) a ha)).congr'
    exact Eventually.of_forall fun _ => diff_congr fun i hi => by
      simp only [eval_sub,eval_C,ha i hi]

theorem Approach.leading (h : Approach S w z F) (hp : flat S z p)
    (hd : p.natDegree < S.card) :
    Tendsto (fun u => diff S (w u) (fun i => p.eval (z i))) F (𝓝 (p.coeff (S.card-1))) := by
  have ht := (tendsto_const_nhds (f:=F) (x:=p.coeff (S.card-1))).sub (h.stable hp)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.sep] with u hu
  rw [error,diff_sub,diff_coeff hu hd,sub_sub_cancel]

end Parcel

end Directions
