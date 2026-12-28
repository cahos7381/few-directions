module

public import Directions.Conic.SpinTrial

/-!
# Adjacent matchings in an arc of consecutive powers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem strip_count (hg : IsPrimitiveRoot g h) (hh : 2*n-3<h) :
    (strip g n).card=2*n-3 := by
  rw [strip,card_image_of_injOn,card_range]
  intro i hi j hj he
  rw [mem_coe,mem_range] at hi hj
  exact Nat.succ.inj (hg.pow_inj (by omega) (by omega) (neg_inj.mp he))

theorem arc_sub (hg : IsPrimitiveRoot g h) (hh : 0<h) (n : ℕ) : arc g n⊆roots h := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hx
  rw [mem_roots hh,←pow_mul,mul_comm,pow_mul,hg.pow_eq_one,one_pow]

theorem arc_hot (hg : IsPrimitiveRoot g h) (hh : n≤h) (hr : r<n)
    (hx : x∈loose (arc g n) (g^r)) :
    ∃ i<n, g^i=x ∧ (r < i ∨ i+i=r) := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  refine ⟨i,hi,rfl,?_⟩
  by_contra! he
  have hy : g^(r-i)∈arc g n := mem_arc.mpr ⟨_,by omega,rfl⟩
  apply hn
  exact ⟨_,hy,fun e => he.2 (by
    have := hg.pow_inj (by omega : i<h) (by omega : r-i<h) e
    omega),by rw [←pow_add, Nat.add_sub_of_le he.1]⟩

theorem arc_rows (hg : IsPrimitiveRoot g h) (hn : 3≤n) (hh : n≤h) :
    (loose (arc g n) (g^(n-2))).card+(loose (arc g n) (g^(n-2+1))).card≤2 := by
  by_cases he : n%2=0
  · have hs : loose (arc g n) (g^(n-2)) ⊆ {g^(n-1),g^((n-2)/2)} := by
      intro x hx
      obtain ⟨i,hi,rfl,hu⟩ := arc_hot hg hh (by omega) hx
      rw [mem_insert,mem_singleton]
      exact (show i=n-1 ∨ i=(n-2)/2 by omega).imp (congrArg _) (congrArg _)
    have ht : loose (arc g n) (g^(n-2+1))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi,rfl,hu⟩ := arc_hot hg hh (by omega) hx
      omega
    rw [ht,card_empty,add_zero]
    exact (card_le_card hs).trans card_le_two
  have hs : loose (arc g n) (g^(n-2)) ⊆ {g^(n-1)} := by
    intro x hx
    obtain ⟨i,hi,rfl,hu⟩ := arc_hot hg hh (by omega) hx
    rw [mem_singleton,show i=n-1 by omega]
  have ht : loose (arc g n) (g^(n-2+1)) ⊆ {g^((n-1)/2)} := by
    intro x hx
    obtain ⟨i,hi,rfl,hu⟩ := arc_hot hg hh (by omega) hx
    rw [mem_singleton,show i=(n-1)/2 by omega]
  exact (Nat.add_le_add (card_le_card hs) (card_le_card ht)).trans (by simp)

theorem size_arc (hg : IsPrimitiveRoot g h) (hn : n≤h) : (arc g n).card=n := by
  rw [arc,card_image_of_injOn,card_range]
  exact fun i hi j hj he =>
    hg.pow_inj ((mem_range.mp hi).trans_le hn) ((mem_range.mp hj).trans_le hn) he

theorem arc_trial (hn : 5≤n) (hh : n≤h) (hg : IsPrimitiveRoot g h) :
    Trial (arc g n) g h n (min (2*n-3) h) (n-2) := by
  have hp : 0<h := by omega
  refine ⟨arc_sub hg hp n,size_arc hg hh,?_,
    mem_arc.mpr ⟨0,by omega,pow_zero _⟩,mem_arc.mpr ⟨1,by omega,pow_one _⟩,
    arc_rows hg (by omega) hh⟩
  rcases lt_or_ge (2*n-3) h with hl|hl
  · rw [arc_codes_of_order hg (by omega) hh,strip_count hg hl,min_eq_left hl.le]
  have he := OneLayer.of_dense hp (arc_sub hg hp n) (by rw [size_arc hg hh];omega)
  rw [he.card hp,min_eq_right hl]

theorem one_run (hn : 5≤n) (hh : n≤h) : Realized n (min (2*n-3) h) 2 h :=
  realize_trial (r:=n-2) hn hh (fun g hg => ⟨arc g n,arc_trial hn hh hg⟩)

theorem gap_three (hn : 5≤n) : Obstruction n (2*n-3) := by
  have ht := one_run hn (show n≤2*n-2 by omega)
  rw [min_eq_left (by omega : 2*n-3≤2*n-2)] at ht
  exact ht.obstruction (by omega) (by omega)

end Turn

end Directions
