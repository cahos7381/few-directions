module

public import Addenda.Angles.AngleFlatCofactor

/-!
# Bounded primitive directions in the free part of the equality system
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

theorem coeff_eval (hu : u 0=0) (i j k l : Fin (n+1)) :
    coeff i j k l ⬝ᵥ (u ∘ Fin.succ)=rise u i j k l := by
  have h := coeff_int hu i j k l
  rw [dot_up] at h
  exact_mod_cast h

theorem lift_tangent (hp : up p∈directions (normals f)) :
    tangent 0 f (Fin.cons (0:ℤ) p) := by
  have hu : (Fin.cons (0:ℤ) p : Fin (n+1) → ℤ) 0=0 := Fin.cons_zero ..
  refine ⟨hu,?_⟩
  intro i j k l t ht he
  rw [←coeff_eval hu]
  have hh := hp _ (coeff_mem ht he)
  rw [dot_up] at hh
  simpa only [Function.comp_def,Fin.cons_succ,Int.cast_eq_zero] using hh

theorem lift_limited (hp : ∀ q,band q → |q ⬝ᵥ p|≤(b:ℤ)) :
    AngleSieve.limited (Fin.cons (0:ℤ) p) b := by
  intro i j k l
  have hu : (Fin.cons (0:ℤ) p : Fin (n+1) → ℤ) 0=0 := Fin.cons_zero ..
  rw [←coeff_eval hu]
  simp only [Function.comp_def,Fin.cons_succ]
  exact hp _ (mem_filter.mp (comparison_mem (i:=i) (j:=j) (k':=k) (l:=l) (t:=0) (by decide))).2

theorem bounded_tangent (hd : 0<degrees f) :
    ∃ (v : Fin (n+1) → ℤ) (φ : Form (Fin (n+1))),
      φ v=1 ∧ tangent 0 f v ∧ AngleSieve.limited v (2^(rank (normals f)+1)) := by
  obtain ⟨A,s,ha⟩ := complete (normals f)
  obtain ⟨i,hi⟩ := missing ha hd
  let p := push A i
  have hn : (Fin.cons (0:ℤ) p : Fin (n+1) → ℤ)≠0 := by
    intro h
    apply push_ne ha.1.1 i
    ext j
    simpa [p] using congrFun h j.succ
  obtain ⟨c,v,φ,hc,hv,hφ⟩ := content hn
  have ht := lift_tangent (push_in ha hi)
  have hl : AngleSieve.limited (Fin.cons (0:ℤ) p) (2^(rank (normals f)+1)) :=
    lift_limited (fun _ hq => by exact_mod_cast push_band ha (fun _ => normal_band) hi hq)
  change tangent 0 f (Fin.cons (0:ℤ) p) at ht
  rw [hv] at ht hl
  exact ⟨v,φ,hφ,ht.reduce hc,hl.reduce hc⟩

end AngleFlat

end Directions
