module

public import Lift30.Background.Structure.BloomFinite

/-!
# Finite versus continuum, with no countably infinite case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

theorem family_of_not_rigid (hn : 5≤n) (hf : ¬Rigid n m) : Family n m := by
  have hu : m≤n.choose 2 := le_of_not_gt (fun h => hf (.inr (.inr h)))
  by_cases hm : m+5≤2*n
  · exact low_family hn hm (by_contra (fun h => hf (.inl ⟨hm,h⟩)))
  by_cases he : m+4=2*n
  · have h : ¬Sparse n := fun h => hf (.inr (.inl ⟨he,h⟩))
    rw [show m=2*n-4 by omega]
    exact flexible_four hn h
  exact high hn (by omega) hu

theorem finite_iff (hn : 5≤n) : (classes n m).Finite ↔ Rigid n m := by
  refine ⟨fun ht => ?_,fun hf => hf.finite hn⟩
  by_contra hf
  have : Finite ↥(classes n m) := ht
  have hl := mk_lt_aleph0 ↥(classes n m)
  rw [((family_of_not_rigid hn hf).many hn).2] at hl
  exact aleph0_lt_continuum.not_gt hl

theorem outside_iff (hn : 5≤n) : outside n m=∅ ↔ Rigid n m := by
  refine ⟨fun ht => ?_,fun hf => hf.empty hn⟩
  by_contra hf
  have hv := ((family_of_not_rigid hn hf).many hn).1
  rw [ht,mk_eq_zero _] at hv
  exact continuum_ne_zero hv.symm

theorem Rigid.catalogue (f : Rigid n m) (hn : 5≤n) (hm : 0<m) :
    classes n m = ↑(host n m m ∪ host n m (m+2)) := by
  ext C
  rw [mem_coe,mem_union]
  constructor
  · rintro ⟨P,hp,he,hl,rfl⟩
    exact (f.fit hn hp he hl).imp (fun h => mem_host h hp hl)
      (fun h => mem_host h hp hl)
  rintro (h|h)
  · exact from_host hm h
  exact from_host (by omega) h

theorem low_catalogue (hn : 5≤n) (hm : m+5≤2*n) (hp : 0<m) (hs : ¬Low n m) :
    classes n m = ↑(host n m m) := by
  ext C
  rw [mem_coe]
  refine ⟨?_,from_host hp⟩
  rintro ⟨P,hP,he,hl,rfl⟩
  apply mem_host _ hP hl
  by_contra hf
  exact hs ((jamison_ellipse_obstruction hn hm).mp ⟨P,hP,he,hl,hf⟩)

theorem four_iff (hn : 5≤n) : (classes n (2*n-4)).Finite ↔ Sparse n := by
  rw [finite_iff hn]
  have hu : 2*n-4≤n.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left n (show 4≤n-1 by omega)
    omega
  unfold Rigid
  exact ⟨fun h => by rcases h with ⟨h,-⟩|⟨-,hc⟩|h <;> first | exact hc | omega,
    fun h => .inr (.inl ⟨by omega,h⟩)⟩

end Turn.Moduli

end Directions
