module

public import Directions.NearMinimum.CompleteObsAdjoin

/-!
# Exact counts for every admissible even number of rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}
namespace Rows
variable (rows : Rows h I T)
include rows

theorem model (hh : 7 ≤ h) (he : Even h) (t : ℕ) :
    ∃ P, Built P h t ∧ (colors P I T).card=h+t*I.card := by
  induction t with
  | zero =>
    obtain ⟨P,hP⟩ := built (by omega : 6 ≤ h) he 0
    have h : poly h = P := eq_of_subset_of_card_le hP.sub
      (by rw [card_roots rows.pos,hP.size];simp)
    exact ⟨P,hP,by rw [←h,rows.initial];simp⟩
  | succ k ih =>
    obtain ⟨P,hP,hc⟩ := ih
    obtain ⟨p,hp,hf⟩ := fresh_open (insert 0 P) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2))
      ⟨0,Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball,dist_zero_right] at hp
    obtain ⟨hp',h₁,h₂⟩ := pair_notMem hP.symm hf
    refine ⟨insert (-p) (insert p P),
      ⟨hP.sub.trans ((subset_insert ..).trans (subset_insert ..)),
      general_pair hP.gen hP.symm hP.nz hf,?_,?_,?_,?_,?_⟩,?_⟩
    · intro x hx
      simp only [mem_insert] at hx ⊢
      rcases hx with rfl|rfl|hx
      · simp
      · exact Or.inl rfl
      exact Or.inr (Or.inr (hP.symm x hx))
    · simp [hP.nz,hp'.symm,Ne.symm (neg_ne_zero.mpr hp')]
    · intro x hx hne
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · rwa [norm_neg]
      · exact hp
      exact hP.disk _ hx hne
    · rw [card_insert_of_notMem h₂,card_insert_of_notMem h₁,hP.size]
      omega
    · rw [pair_count hP.symm hP.nz hf,hP.size,hP.dirs]
      ring
    rw [rows.adjoin hP hf,hc]
    ring

theorem model_exact (hh : 7 ≤ h) (he : Even h) (ht : 2*t+5 ≤ h) :
    ∃ P, Exact P (poly h) (h+2*t) (2*t) ((t+1)*h+t^2) ∧
      Config P I T ∧ (data P I T).card=h+t*I.card := by
  obtain ⟨P,hp,hc⟩ := rows.model hh he t
  refine ⟨P,exact_of_polygon hp.sub hp.gen hp.size hp.dirs
    (by rw [card_roots rows.pos]) (by rwa [card_roots rows.pos])
    (by omega : 3 ≤ h) (Subset.refl _) (fun _ hx => roots_unit rows.pos hx) hp.disk,
    rows.config hp.gen hp.sub,?_⟩
  rwa [size]

end Rows

end RimRows

end Directions
