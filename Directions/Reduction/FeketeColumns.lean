module

public import Directions.Reduction.FeketeMaximum

/-!
# The product formula in arbitrary enumerations and the exact exchange ratio
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

variable {κ : Type*} {F : Fin l ≃ S}

def node {κ : Type*} {A : Finset ℂ} (F : κ ≃ A) (i : κ) : ℂ := (F i).1

theorem node_mem {E : κ ≃ A} (i : κ) : node E i ∈ A := (E i).2

theorem node_inj {E : κ ≃ A} : Function.Injective (node E) :=
  fun _ _ he => E.injective (Subtype.ext he)

theorem prod_nodes [Fintype κ] (E : κ ≃ A) (f : ℂ → ℝ) :
    (∏ i, f (node E i)) = ∏ z ∈ A, f z := by
  rw [Finset.prod_subtype A (p:=fun z => z∈A) (fun _ => Iff.rfl)]
  exact E.prod_comp (fun z => f z.val)

theorem prod_others (F : Fin l ≃ S) (i : Fin l) (f : ℂ → ℝ) :
    (∏ j∈univ.erase i, f (node F j)) = ∏ z ∈ S.erase (node F i), f z := by
  refine prod_bij (fun j _ => node F j) (fun j hj => mem_erase.mpr
    ⟨node_inj.ne (mem_erase.mp hj).1,node_mem _⟩)
    (fun _ _ _ _ he => node_inj he) ?_ (fun _ _ => rfl)
  intro b hb
  obtain ⟨hne,hm⟩ := mem_erase.mp hb
  obtain ⟨j,hj⟩ := F.surjective ⟨b,hm⟩
  have he : node F j=b := congrArg Subtype.val hj
  exact ⟨j,mem_erase.mpr ⟨fun h => hne (he.symm.trans (congrArg (node F) h)),mem_univ _⟩,he⟩

theorem triangle_product (f : Fin l → Fin l → ℝ) (hs : ∀ i j, f i j=f j i) :
    (∏ i, ∏ j∈univ.erase i, f i j) = ∏ i, ∏ j>i, f j i ^ 2 := by
  let g := fun i j => if i<j then f j i else 1
  have h (i : Fin l) : (∏ j∈univ.erase i, f i j) = (∏ j, g i j) * ∏ j, g j i := by
    rw [← prod_mul_distrib,←prod_erase (a:=i) univ (by simp [g])]
    apply prod_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with ht|ht
    · simp [g,ht,not_lt_of_ge ht.le]
    simp [g,ht,not_lt_of_ge ht.le,hs i j]
  have he (i : Fin l) : (∏ j, g i j) = ∏ j>i, f j i := by
    have hi : Ioi i = univ.filter (i < ·) := by ext;simp
    rw [hi,prod_filter]
  simp_rw [h]
  rw [prod_mul_distrib,prod_comm (f:=fun i j => g j i)]
  simp_rw [he,prod_pow,sq]

theorem chosen_modulus (F : Fin l ≃ S) (v : ℂ) (w : ℂ → ℂ) :
    ‖(anchor (project v ∘ node F) (w ∘ node F)).det‖ ^ 2 = score v w S := by
  rw [MaxVol.modulus,score,prod_mul_distrib,← prod_nodes F (fun z => ‖w z‖),
    ←prod_nodes F (fun z => ‖jac S v z‖),mul_comm]
  simp only [Function.comp_apply]
  congr 1
  have hi (i : Fin l) : ‖jac S v (node F i)‖ = ∏ j ∈ univ.erase i,
      gap v (node F i) (node F j) := by rw [jac_mod,prod_others]
  simp_rw [hi,triangle_product (fun i j => gap v (node F i) (node F j))
    (fun _ _ => gap_symm ..)]
  rfl

theorem chosen_ratio (F : Fin l ≃ S) (G : κ ≃ ↥(A \ S)) (v : ℂ) (w : ℂ → ℂ)
    (i : Fin l) (j : κ) :
    ‖ratios (project v ∘ node F) (w ∘ node F) (project v ∘ node G) (w ∘ node G) i j‖ ^ 2 =
      ratio v w S (node F i) (node G j) := by
  rw [MaxVol.coordinate_mod,mul_pow,div_pow,amp_mod,amp_mod,ratio,jac_mod,
    ←prod_others F i (gap v (node G j)),←prod_others F i (gap v (node F i))]
  rfl

theorem Chosen.matrix (h : Chosen v w A S) (F : Fin l ≃ S) (G : κ ≃ ↥(A \ S)) :
    Selected (project v ∘ node F) (w ∘ node F) (project v ∘ node G) (w ∘ node G) := by
  have hz := (Plex.injective h.nonreal).comp (node_inj (E:=F))
  have hd (i : Fin l) : (w ∘ node F) i≠0 := h.nonzero _ (h.sub (node_mem i))
  have he (j : κ) : (w ∘ node G) j≠0 := h.nonzero _ (mem_sdiff.mp (node_mem j)).1
  refine ⟨hz,hd,he,?_⟩
  intro i j
  rw [replace_column hz (amp_good hd),norm_mul]
  have hu := (chosen_ratio F G v w i j).trans_le (h.exchange (node_mem i) (node_mem j))
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  nlinarith only [hu]

theorem sum_nodes [Fintype κ] (E : κ ≃ A) (f : ℂ → ℂ) :
    (∑ i, f (node E i)) = ∑ z ∈ A, f z := by
  rw [Finset.sum_subtype A (p:=fun z => z∈A) (fun _ => Iff.rfl)]
  exact E.sum_comp (fun z => f z.val)

def hankelOn (A : Finset ℂ) (v : ℂ) (w : ℂ → ℂ) (l : ℕ) :
    Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => ∑ x∈A, w x * project v x ^ (i.val+j.val)

theorem split_matrix [Fintype κ] (hs : S⊆A) (F : Fin l ≃ S) (G : κ ≃ ↥(A \ S))
    (v : ℂ) (w : ℂ → ℂ) :
    moments (project v ∘ node F) (w ∘ node F) (project v ∘ node G) (w ∘ node G) =
      hankelOn A v w l := by
  ext i j
  let t := fun x => w x * project v x ^ (i.val+j.val)
  change (∑ a, t (node F a)) + (∑ b, t (node G b)) = ∑ x∈A, t x
  rw [sum_nodes,sum_nodes,add_comm,sum_sdiff hs]

end Fekete

end Directions
