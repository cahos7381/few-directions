module

public import Addenda.Asymptotics.Anti28Count

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Param

variable {r : ℕ} {S : Finset ℝ} {A : ℝ → V → ℝ}

theorem Template.tangent (h : Template S r A) (hS : 2*r+2 < S.card)
    (s : ℝ) (hs : s∈S) : A s (dir s s)=0 := by
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (s:=S.erase s) (n:=r+1)
    (by rw [card_erase_of_mem hs]; omega)
  have hB' : B ⊆ S := hB.trans (erase_subset ..)
  obtain ⟨L,_,hi⟩ := Poly.formula (S:=B) (r:=r) (by omega)
  have hd : r+1 < (S \ B).card := by
    rw [card_sdiff_of_subset hB',hc]
    omega
  have he : A s (dir s s) = -A s (dir s s) := by
    calc
      _ = ∑ i : ↥B, A i (dir i s) * L i s := (h.recover hB' hd hi s hs s).symm
      _ = ∑ i : ↥B, -(A s (dir s i) * L i s) := by
        apply sum_congr rfl
        intro i _
        obtain ⟨hne,hm⟩ := mem_erase.mp (hB i.property)
        rw [h.skew hm hs hne,neg_mul]
      _ = _ := by rw [Finset.sum_neg_distrib,hi _ (dir_poly (h.row s hs).form s)]
  have hz : (2:ℝ)*A s (dir s s) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

variable {ι : Type*} {p : ι → V} {E : Finset ι}

theorem tangent_choice (ho : ∀ i∈E, Outside (p i)) (hS : 2*E.card < S.card) :
    ∃ s∈S, ∀ i∈E, tri (point s) (p i) (dir s s) ≠ 0 := by
  let bad := fun i => S.filter fun s => polar (p i) s = 0
  have hc (i : ι) (hi : i∈E) : (bad i).card ≤ 2 := by
    by_contra! hn
    obtain ⟨s,hs⟩ := (ho i hi).polar_ne
    exact hs ((polar_poly (p i)).vanish hn (fun x hx => (mem_filter.mp hx).2) s)
  have he : (E.biUnion bad).card ≤ 2*E.card := by
    apply card_biUnion_le.trans
    simpa [mul_comm] using sum_le_card_nsmul E (fun i => (bad i).card) 2 hc
  obtain ⟨s,hs,hg⟩ := exists_mem_notMem_of_card_lt_card (he.trans_lt hS)
  refine ⟨s,hs,?_⟩
  intro i hi hz
  apply hg
  apply mem_biUnion.mpr
  refine ⟨i,hi,mem_filter.mpr ⟨hs,?_⟩⟩
  rw [show polar (p i) s = -tri (point s) (p i) (dir s s) by
    simp [point,dir,tri,polar]; ring,hz,neg_zero]

theorem not_outside (s : ℝ) : ¬Outside (point s) := by simp [Outside,point]

/-- N≥2r+3 points on one reference conic imply at most r-1 outside
points, using the extra zero of a row in the tangent direction. -/
theorem few_outside (hg : NoThree p) (hr : 1 ≤ r) (hh : HasRows p r)
    (hS : 2*r+2 < S.card) (j : ℝ → ι) (hj : ∀ s∈S, p (j s) = point s)
    (ho : ∀ i∈E, Outside (p i)) : E.card < r := by
  obtain ⟨T,ht,hn⟩ := hh
  let A := fun s => T (j s)
  have ha : Template S r A := by
    constructor
    · intro s hs
      rw [← hj s hs]
      exact ⟨ht.form _,ht.shift _⟩
    intro s hs t ht'
    rw [← hj t ht',← hj s hs]
    exact ht.swap _ _
  have he (i : ι) (hi : i∈E) : ∀ Y, T i Y = 0 := by
    apply ha.outside_zero hS (ho i hi) (F:=T i) ⟨ht.form i,ht.shift i⟩
    intro s hs
    rw [← hj s hs]
    exact ht.swap _ _
  have hE := ht.zeros hg hr hn he
  obtain ⟨s,hs,hgood⟩ := tangent_choice (S:=S) ho (by omega)
  have hnot : j s ∉ E := by
    intro h
    have hq := ho _ h
    rw [hj s hs] at hq
    exact not_outside s hq
  by_cases hu : ∀ Y, T (j s) Y = 0
  · have hw : ∀ i∈insert (j s) E, ∀ Y, T i Y = 0 := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact hu
      exact he i hi
    have hc := ht.zeros hg hr hn hw
    rw [card_insert_of_notMem hnot] at hc
    exact hc
  push Not at hu
  obtain ⟨b,hb⟩ := hu
  let P : Option ι → V := fun i => i.elim (dir s s) p
  have hzero : ∀ i ∈ insertNone E, T (j s) (P i) = 0 := by
    rintro (_|i) hi
    · exact ha.tangent hS s hs
    change T (j s) (p i) = 0
    rw [ht.swap,he i (some_mem_insertNone.mp hi),mul_zero]
  have hd : ∀ i ∈ insertNone E, ∀ k ∈ insertNone E, i≠k →
      tri (p (j s)) (P i) (P k) ≠ 0 := by
    rintro (_|i) hi (_|k) hk hne
    · exact False.elim (hne rfl)
    · rw [hj s hs,tri.swap]
      exact neg_ne_zero.mpr (hgood k (some_mem_insertNone.mp hk))
    · rw [hj s hs]
      exact hgood i (some_mem_insertNone.mp hi)
    have h₁ : j s ≠ i := fun hx => hnot (hx ▸ some_mem_insertNone.mp hi)
    have h₂ : j s ≠ k := fun hx => hnot (hx ▸ some_mem_insertNone.mp hk)
    exact hg _ _ _ h₁ h₂ (fun hx => hne (congrArg some hx))
  have hc := Pencil.count (F:=T (j s)) (q:=p (j s)) ⟨ht.form _,ht.shift _⟩
    hr hb hzero hd
  rw [card_insertNone] at hc
  exact hc

end Param
end Directions.Anti

