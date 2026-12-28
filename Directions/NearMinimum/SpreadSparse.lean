module

public import Directions.NearMinimum.SpreadInverse

/-!
# A sharper quadratic estimate when all conics are sparse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

theorem Diagram.thin_of_limit (a : Diagram P I) (hv : a.Clean V)
    (hcap : ∀ X ⊆ P, OnConic X → X.card ≤ q+3) : a.Thin V q := by
  intro i hi z hz hs
  have ht := Tri.mem (a.valid _ hi)
  have hsub : (a.d i).pts ∪ locus (V i) z ⊆ P :=
    union_subset ht (fun p hp => (hv i hi p (mem_filter.mp hp).1).1)
  have hd : Disjoint (a.d i).pts (locus (V i) z) :=
    disjoint_left.mpr fun p hp hh => (hv _ hi p (mem_filter.mp hh).1).2 hp
  have he := hcap _ hsub (on_conic.mpr ⟨z,hz,fun x hx =>
    (mem_union.mp hx).elim (hs x) (fun h => (mem_filter.mp h).2)⟩)
  rw [card_union_of_disjoint hd,Tri.card (a.valid _ hi)] at he
  omega

theorem Chart.common (a : Chart P I) (hv : a.Clean V) (hq : 1≤q) (ht : a.Thin V q)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    (a.row V i ∩ a.row V j).card ≤ q := by
  refine le_trans ?_ (a.cap hv hq ht hi (line (a.frame i) (a.frame j)))
  apply card_le_card
  intro t hx
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  obtain ⟨ha,hr⟩ := a.equivalent hv hi hx
  exact mem_filter.mpr ⟨hx,incidence ha (a.equivalent hv hj hy).1 (fun he =>
    hne (a.inj hi hj he)) hr⟩

theorem Diagram.quadratic (a : Diagram P I) (hv : a.Clean V) (hq : 1≤q) (ht : a.Thin V q) :
    (mass I V)^2 ≤ (a.spectrum V).card*(mass I V + I.card*(I.card-1)*q) := by
  obtain ⟨d,rfl⟩ := a.exists_chart
  have hw := weighted I (I.biUnion (d.row V)) (d.row V) (fun _ => 1)
    (fun i hi => subset_biUnion_of_mem _ hi)
  simp only [sum_const,smul_eq_mul,mul_one,one_pow] at hw
  rw [sum_congr rfl (fun i hi => d.row_size hv hi)] at hw
  apply hw.trans
  refine Nat.mul_le_mul (d.palette (fun _ _ => Subset.refl _)) ?_
  rw [mul_assoc,←smul_eq_mul,←sum_const]
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [←add_sum_erase _ _ hi,inter_self,d.row_size hv hi]
  apply Nat.add_le_add_left
  apply le_trans (sum_le_card_nsmul _ _ _ (fun j hj =>
    d.common hv hq ht hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm))
  rw [card_erase_of_mem hi,smul_eq_mul]

end Spread

end Views

end Directions
