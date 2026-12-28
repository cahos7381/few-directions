module

public import Directions.NearMinimum.CapRank

/-!
# High direction counts at any prescribed small interior count

Perturb a tangent intersection first radially and then freely, so
the cap persists but every new spoke avoids the older directions.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Cardinal Filter Topology

variable {A : Finset ℂ} {p q x : ℂ} {k n m : ℕ}

def Stable (A : Finset ℂ) (p q : ℂ) :=
  1 < ‖q‖ ∧ cap A p ⊆ innerPoints (insert q A)

def Clear (A : Finset ℂ) (p q : ℂ) := ∀ x ∈ A \ cap A p, (x*conj q).re ≤ 1

theorem clear_open (A : Finset ℂ) (p : ℂ) :
    IsOpen {q | ∀ x ∈ A \ cap A p, (x*conj q).re < 1} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun x _ => isOpen_lt (by fun_prop) continuous_const

theorem Focus.free (a : Focus A p k) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U, Stable A p q ∧ Clear A p q := by
  let S := {q | Stable A p q}
  let T := {q : ℂ | ∀ x ∈ A \ cap A p, (x*conj q).re < 1}
  have hp : p ∈ interior S := mem_interior_iff_mem_nhds.mpr a.eventually
  refine ⟨interior S ∩ T,isOpen_interior.inter (clear_open A p),?_,fun q hq =>
    ⟨interior_subset hq.1,fun x hx => (hq.2 x hx).le⟩⟩
  have hc : Continuous (fun r : ℝ => r • p) := by fun_prop
  have hs : ∀ᶠ r : ℝ in 𝓝[<] 1, r • p ∈ interior S :=
    (hc.continuousWithinAt (x := 1) (s := Set.Iio 1))
      (isOpen_interior.mem_nhds (by simpa using hp))
  obtain ⟨r,hr,hr'⟩ := (hs.and (show ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨_,hr,?_⟩
  intro x hx
  have hle : (x*conj p).re ≤ 1 :=
    le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_cap.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  rw [real_smul,map_mul,conj_ofReal,mul_left_comm x (r : ℂ),re_ofReal_mul]
  exact (mul_le_of_le_one_right hr'.1.le hle).trans_lt hr'.2

theorem unit_visible (hg : General A) (hx : x ∈ A) (hu : ‖x‖ = 1)
    (hh : ∀ y ∈ A, ‖y‖ = 1 ∨ (x*conj y).re ≤ 1) : Vertex A x := by
  apply vertex_axis hg hx (unit_ne hu)
  intro y hy
  rw [unit_conj hu,one_re,proj_swap]
  exact (hh _ hy).elim (dot_le hu) id

theorem Focus.exact_inner (a : Focus A p k) (hs : Stable A p q) (hc : Clear A p q)
    (hg : General (insert q A)) : innerPoints (insert q A) = cap A p := by
  apply Subset.antisymm _ hs.2
  intro x hx
  have hn := inner_not_vertex hx
  obtain ⟨hm,hi⟩ := mem_inner.mp hx
  rcases mem_insert.mp hm with rfl|hx'
  · exfalso
    apply hn (furthest hg (mem_insert_self ..) (norm_pos_iff.mp (zero_lt_one.trans hs.1)) ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact le_rfl
    rw [a.unit _ hy]
    exact hs.1.le
  by_contra h
  apply hn (unit_visible hg (mem_insert_of_mem hx') (a.unit _ hx') ?_)
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact Or.inr (hc _ (mem_sdiff.mpr ⟨hx',h⟩))
  exact Or.inl (a.unit _ hy)

theorem Focus.many (a : Focus A p k) :
    Cardinal.mk (multiClasses (A.card+1) k ((lines A).card+A.card)) = 𝔠 := by
  obtain ⟨U,ho,hu,h⟩ := a.free
  obtain ⟨b,hb,hf⟩ := fresh_open A ho hu
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho.inter (open_fresh A)) b (Set.mem_inter hb hf)
  let f : ℝ → ℂ := fun t => b + t
  have ht (x) (hx : x ∈ Set.Ioo 0 r) : f x ∈ Metric.ball b r := by
    rw [Metric.mem_ball,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_left,Complex.norm_of_nonneg hx.1.le]
    exact hx.2
  refine many_marked (span_plane a.unit.general a.size) (mk_Ioo_real hr) f (fun t => insert (f t) A)
    (fun _ _ _ _ e => ofReal_injective (add_left_cancel e)) (fun _ _ => subset_insert ..)
    (fun _ _ => mem_insert_self ..) ?_
  intro t htr
  have hA := hs (ht t htr)
  obtain ⟨h₁,h₂⟩ := h _ hA.1
  have hf : Fresh A (f t) := hA.2
  have hg := Filling.general_fan a.unit hf.inj
  exact ⟨_,hg,card_insert_of_notMem hf.1,by rw [a.exact_inner h₁ h₂ hg,a.count],hf.count,rfl⟩

theorem all_high (hn : 2*k+4 ≤ n) (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
  change m ≤ a + a.choose 2 at hu
  obtain ⟨A,hA,hU,hk⟩ := circle_range (a := a) (k := m-a) (by omega) (by omega) (by omega)
  obtain ⟨p,h⟩ := choose_focus (k := k) hU (by omega)
  have ht := h.many
  rwa [hA,hk,Nat.sub_add_cancel (by omega)] at ht

end Moving

end Directions
