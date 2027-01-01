/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaAxis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Linear independence of complex exponentials on a neighbourhood. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open Complex

variable {ι : Type*} {s : Finset ι} {a c : ι → ℂ} {t₀ : ℂ}

theorem exp_deriv (s : Finset ι) (a c : ι → ℂ) (t : ℂ) :
    HasDerivAt (fun w => ∑ i∈s, c i*exp (a i*w))
      (∑ i∈s, c i*a i*exp (a i*t)) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' t).const_mul (a i)).cexp).const_mul (c i)
  simpa only [mul_one,mul_assoc,mul_comm (exp (a i*t))] using h

theorem eliminate (h : ∀ᶠ t in 𝓝 t₀, ∑ i∈s, c i*exp (a i*t)=0) {i : ι} (hi : i∈s) :
    ∀ᶠ t in 𝓝 t₀, ∑ j∈s.erase i, (c j*(a j-a i))*exp (a j*t)=0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with t ht
  have hd := exp_deriv s a c t
  have hd' : HasDerivAt (fun _ : ℂ => (0:ℂ)) (∑ i∈s,c i*a i*exp (a i*t)) t :=
    hd.congr_of_eventuallyEq (ht.mono fun _ hw => hw.symm)
  have hz := hd'.unique (hasDerivAt_const _ _)
  have he : ∑ j∈s, (c j*(a j-a i))*exp (a j*t)=0 := by
    calc
      _ = (∑ j∈s,c j*a j*exp (a j*t))-(∑ j∈s,c j*exp (a j*t))*a i := by
        rw [sum_mul,←sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [hz,ht.self_of_nhds,zero_mul,sub_zero]
  rw [←sum_erase_add _ _ hi] at he
  simpa only [sub_self,mul_zero,zero_mul,add_zero] using he

theorem exp_class (h : ∀ᶠ t in 𝓝 t₀, ∑ i∈s, c i*exp (a i*t)=0) (u : ℂ) :
    ∑ i∈s with a i=u, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hu : ∀ i∈s,a i=u
    · rw [filter_true_of_mem hu]
      apply (mul_eq_zero.mp (show (∑ i∈s,c i)*exp (u*t₀)=0 by
        rw [sum_mul]
        exact (sum_congr rfl (fun i hi => by rw [hu _ hi])).trans h.self_of_nhds)).resolve_right
        (exp_ne_zero _)
    push Not at hu
    obtain ⟨i,hi,hn⟩ := hu
    have he := ih _ (erase_ssubset hi) (eliminate h hi)
    rw [filter_erase,erase_eq_of_notMem (by simp [hn])] at he
    have hh : (∑ j∈s with a j=u, c j)*(u-a i) = 0 := by
      rw [sum_mul]
      apply Eq.trans _ he
      exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn.symm)

theorem exp_distinct (hs : s.Nonempty) (ha : Set.InjOn a ↑s) (hc : ∀ i∈s,c i≠0) :
    ¬∀ᶠ t in 𝓝 t₀, ∑ i∈s, c i*exp (a i*t)=0 := by
  intro h
  obtain ⟨i,hi⟩ := hs
  have hz := exp_class h (a i)
  have he : s.filter (fun j => a j=a i) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    exact ⟨fun hh => ha hh.1 hi hh.2,fun hj => hj.symm ▸ ⟨hi,rfl⟩⟩
  rw [he,sum_singleton] at hz
  exact hc _ hi hz

end Amoeba

end ComplexGap

end Directions.Critical
