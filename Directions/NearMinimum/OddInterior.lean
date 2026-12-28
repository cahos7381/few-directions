module

public import Directions.NearMinimum.FixedSpectrum
public import Directions.NearMinimum.ApexRigid

/-!
# Odd interior count forces a single pole at even size

The proof only needs oddness of the interior count to exclude a
centrally symmetric configuration. No assumption about a unique
interior point occurs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

variable {P Q A : Finset ℂ} {p : ℂ} {h : ℕ}

theorem inner_not_symmetric (hi : Odd (innerPoints P).card) (hz : 0 ∉ P)
    (hs : ∀ x ∈ P, -x ∈ P) : False := by
  let F := multiplyBy (-1) (by norm_num)
  have he : P.image F = P := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => by simpa [F] using hs x hx
    rw [card_image_of_injective _ F.injective]
  obtain ⟨x,hx,hn⟩ := odd_asymmetric hi (fun h => hz (mem_inner.mp h).1)
  have hm := mem_image_of_mem F hx
  rw [←inner_image,he,show F x = -x by simp [F]] at hm
  exact hn hm

theorem Alternatives.odd_inner_off (ha : Alternatives Q) (hg : General Q)
    (hn : 10^6 ≤ Q.card) (hod : Odd (innerPoints Q).card)
    (hm : (lines Q).card+4 ≤ 2*Q.card) (hi : 2 ≤ (innerPoints Q).card) :
    ∃ p h, Outlying Q p h := by
  rcases ha with hd|hp|hh|ho
  · have hE : EllipseOrCentre Q := ⟨AffineEquiv.refl ℝ ℂ, fun _ hx => hd _ hx⟩
    have := inner_at_most_one hE
    omega
  · rw [card_lines] at hm
    have := para_lower hp
    omega
  · rw [card_lines] at hm
    by_cases hz : 0 ∈ Q
    · have hc := card_erase_of_mem hz
      have ht : ∀ x ∈ Q.erase 0, Hyp x := fun x hx =>
        (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have := hyperbola_with_centre hg hz (erase_subset ..) ht (by omega)
      omega
    have hc := (hyper_extremal (A := Q) (fun t ht => (hh _ ht).resolve_left
      (fun e => hz (e ▸ ht)))).2 hm
    exact (inner_not_symmetric hod hz hc.2).elim
  exact ho

theorem Outlying.odd_inner_one (ho : Outlying Q p h) (hg : General Q)
    (hn : 10^6 ≤ Q.card) (heven : Even Q.card) (hod : Odd (innerPoints Q).card)
    (hm : (lines Q).card+4 ≤ 2*Q.card) (hk : 4*(innerPoints Q).card+37 < Q.card) :
    Q = insert p (onCircle Q) ∧ Saturated (onCircle Q) p h := by
  rw [card_lines] at hm
  let A := onCircle Q
  have hs : A ⊆ Q := filter_subset ..
  have hsize : Q.card ≤ A.card+3 := ho.size_zero
  have hlarge : 55 ≤ A.card := by omega
  have hz : 0 ∉ Q := by
    intro h
    have m := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hb : Q.card ≤ A.card+2 := ho.size_nonzero hz
  have hall : ∀ x ∈ Q, x ∈ A ∨ x = p ∨ x = -p := by
    intro x hx
    by_cases he : x ∈ A
    · exact Or.inl he
    have ht := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at ht
    exact Or.inr (ht.resolve_left (fun e => hz (e ▸ hx)))
  have hpos : p ∉ A := fun h => ho.off (onCircle_unit Q p h)
  by_cases hopp : -p ∈ Q
  · have he : Even h := by
      by_contra h
      have := Filling.odd_many hg ho.mem hopp ho.nz ho.off hs
        (Nat.not_even_iff_odd.mp h) ho.regular ho.size hlarge
      omega
    have hn' : -p ∉ insert p A := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun e => ho.nz (neg_eq_self.mp e),fun h =>
        ho.off (by rw [← norm_neg]; exact onCircle_unit Q _ h)⟩
    have hlow := card_le_card (insert_subset hopp (insert_subset ho.mem hs))
    rw [card_insert_of_notMem hn',card_insert_of_notMem hpos] at hlow
    have hne : ∃ x ∈ A, -x ∉ A := by
      by_contra! h
      apply inner_not_symmetric hod hz
      intro x hx
      rcases hall _ hx with ha|rfl|rfl
      · exact hs (h x ha)
      · exact hopp
      rw [neg_neg]; exact ho.mem
    obtain ⟨x,hx,hneg,hr',hG,hc⟩ := Filling.asym_restore hg ho.mem hopp ho.nz ho.off
      hs ho.pos he ho.regular hne
    have hcount := card_insert_of_notMem hx
    have hsat := Chord.saturated hG (subset_insert ..) (mem_insert_self ..)
      ho.off ho.pos hr' (by have := card_le_card hc; omega)
    have hh : (insert x A \ Q).card ≤ 1 := by
      have ht : insert x A \ Q ⊆ {x} := by
        intro y hy
        obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
        exact mem_singleton.mpr ((mem_insert.mp hy).resolve_right (fun he => hny (hs he)))
      exact (card_le_card ht).trans (card_singleton _).le
    have hle := card_le_card hsat.sub
    rw [card_roots ho.pos] at hle
    obtain ⟨t,ht,u,hu,hne',ht',hu'⟩ := hsat.contacts
    have hnr := hsat.not_quarter ho.mem hg (by omega) (Or.inr hopp) hh (by omega) ht hu hne' ht' hu'
    have hfull : insert x A = roots h := by
      refine Subset.antisymm hsat.sub ?_
      intro v hv
      by_contra hmiss
      obtain ⟨hvn,heq⟩ := hsat.only_axis ht hu hne' ht' hu' hnr hv hmiss
      have hv' : -v ∈ A := (mem_insert.mp hvn).resolve_left (fun e => by
        have hx' : -(-v) ∈ A := e.symm ▸ hneg
        exact hmiss (mem_insert_of_mem (by rwa [neg_neg] at hx')))
      exact Chord.axis_forbidden hg ho.mem ho.off (hs hv') (onCircle_unit Q _ hv')
        (Or.inr hopp) ho.nz (by rw [neg_sq,heq];exact ht'.axis_eq hu' hne')
    have hcard := congrArg Finset.card hfull
    rw [card_roots ho.pos] at hcard
    rw [Nat.even_iff] at he heven
    omega
  have hhigh : Q ⊆ insert p A := by
    intro x hx
    rcases hall _ hx with ha|e|e
    · exact mem_insert_of_mem ha
    · exact mem_insert.mpr (Or.inl e)
    exact (hopp (e ▸ hx)).elim
  have hhi := card_le_card hhigh
  rw [card_insert_of_notMem hpos] at hhi
  change Q = insert p A ∧ Saturated A p h
  exact ⟨Subset.antisymm hhigh (insert_subset ho.mem hs),
    Chord.saturated hg hs ho.mem ho.off ho.pos ho.regular (by omega)⟩

end Directions
