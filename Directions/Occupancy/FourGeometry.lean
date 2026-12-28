module

public import Directions.Occupancy.ReflectedArc
public import Directions.Occupancy.FourNecessary

/-!
# Off-centre points at 2n−4

An odd configuration with exactly one interior point and this many
directions must already be centred. This uses equality in the one-pole
bound, after restoring one vertex when two opposite poles are present.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {Q P : Finset ℂ} {p z : ℂ} {n : ℕ}

theorem Outlying.saturated (ho : Outlying Q p n) (hg : General Q)
    (hi : SingleInterior Q z) (hn : 58 ≤ Q.card)
    (hm : (lines Q).card + 4 ≤ 2*Q.card) :
    40 < n ∧ Q = insert p (onCircle Q) ∧ Chord.Saturated (onCircle Q) p n := by
  rw [card_lines] at hm
  let A := onCircle Q
  have hs : A ⊆ Q := filter_subset ..
  have hsize : Q.card ≤ A.card+3 := ho.size_zero
  have hlarge : 55 ≤ A.card := by omega
  have hN : 40 < n := by have : A.card ≤ n := ho.regular.size ho.pos; omega
  have hz : 0 ∉ Q := by
    intro h
    have m := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hb : Q.card ≤ A.card+2 := ho.size_nonzero hz
  have hall : ∀ x ∈ Q, x ∈ A ∨ x = p ∨ x = -p := by
    intro x hx
    by_cases he : x ∈ A
    · exact Or.inl he
    have h := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at h
    exact Or.inr (h.resolve_left (fun e => hz (e ▸ hx)))
  have hr : ∀ x ∈ Q, x ∈ roots n ∨ x = p ∨ x = -p :=
    fun _ h => (hall _ h).imp_left (fun ha => ho.regular.sub ha)
  have hpos : p ∉ A := fun h => ho.off (onCircle_unit Q p h)
  have hpl := card_le_card (insert_subset ho.mem hs)
  rw [card_insert_of_notMem hpos] at hpl
  by_cases hopp : -p ∈ Q
  · have he : Even n := by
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
      apply no_unique_symmetric hg hi hz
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
    obtain ⟨t,ht,u,hu,hne',ht',hu'⟩ := hsat.contacts
    have hnr := hsat.sparse ho.mem hi (Or.inr hopp) hh hN ht hu hne' ht' hu'
    have hfull : insert x A = roots n := by
      refine Subset.antisymm hsat.sub ?_
      intro v hv
      by_contra hmiss
      obtain ⟨hvn,heq⟩ := hsat.only_axis ht hu hne' ht' hu' hnr hv hmiss
      have hv' : -v ∈ A := (mem_insert.mp hvn).resolve_left (fun e => by
        have hx' : -(-v) ∈ A := e.symm ▸ hneg
        exact hmiss (mem_insert_of_mem (by rwa [neg_neg] at hx')))
      exact Chord.axis_forbidden hg ho.mem ho.off (hs hv') (onCircle_unit Q _ hv')
        (Or.inr hopp) ho.nz (by rw [neg_sq,heq];exact ht'.axis_eq hu' hne')
    exact (hsat.not_even ho.mem hg hi (Or.inr hopp) hh hN hr
      (by rw [hfull,card_roots ho.pos]; exact he)).elim
  have hhigh : Q ⊆ insert p A := by
    intro x hx
    rcases hall _ hx with ha|e|e
    · exact mem_insert_of_mem ha
    · exact mem_insert.mpr (Or.inl e)
    exact (hopp (e ▸ hx)).elim
  have hhi := card_le_card hhigh
  rw [card_insert_of_notMem hpos] at hhi
  have hsat := Chord.saturated hg hs ho.mem ho.off ho.pos ho.regular (by omega)
  exact ⟨hN,Subset.antisymm hhigh (insert_subset ho.mem hs),hsat⟩

theorem Outlying.four_even (ho : Outlying Q p n) (hg : General Q)
    (hi : SingleInterior Q z) (hn : 58 ≤ Q.card)
    (hm : (lines Q).card + 4 ≤ 2*Q.card) : Even Q.card := by
  obtain ⟨hN,he,hsat⟩ := ho.saturated hg hi hn hm
  have hs : onCircle Q ⊆ Q := filter_subset ..
  have hsmall : (onCircle Q \ Q).card ≤ 1 := by
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty]; omega
  have hr : ∀ x ∈ Q, x ∈ roots n ∨ x = p ∨ x = -p := by
    intro x hx
    rw [he] at hx
    exact (mem_insert.mp hx).elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inl (hsat.sub h))
  have hm' := hsat.not_even ho.mem hg hi (Or.inl hs) hsmall hN hr
  have hc := congrArg Finset.card he
  rw [card_insert_of_notMem (fun h => ho.off (onCircle_unit Q _ h))] at hc
  rw [Nat.even_iff] at hm' ⊢
  omega

theorem Alternatives.four (ha : Alternatives Q) (hg : General Q)
    (hi : SingleInterior Q z) (hn : 58 ≤ Q.card)
    (hm : (lines Q).card + 4 ≤ 2*Q.card) :
    DiscType Q ∨ ∃ p n, Outlying Q p n := by
  rcases ha with hd | hp | hh | ⟨p,h,ho⟩
  · exact Or.inl hd
  · rw [card_lines] at hm
    have := para_lower hp
    omega
  · rw [card_lines] at hm
    by_cases hz : 0 ∈ Q
    · have hc := card_erase_of_mem hz
      have ht : ∀ x ∈ Q.erase 0, Hyp x :=
        fun x hx => (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have := hyperbola_with_centre hg hz (erase_subset ..) ht (by omega)
      omega
    exact (no_unique_symmetric hg hi hz ((hyper_extremal (A := Q) (fun t ht => (hh _ ht).resolve_left
      (fun e => hz (e ▸ ht)))).2 hm).2).elim
  exact Or.inr ⟨p,h,ho⟩

theorem single_alternatives (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P z) (hm : (lines P).card ≤ 2*P.card) :
    ∃ F : PlaneMap, Alternatives (P.image F) := by
  exact Corners.single_full hg hi hn hm

theorem four_reduction (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P z) (hm : (lines P).card+4 ≤ 2*P.card) :
    CentredEllipse P z ∨ ∃ (F : PlaneMap) (p : ℂ) (n : ℕ), Outlying (P.image F) p n := by
  obtain ⟨F,hF⟩ := single_alternatives hn hg hi (by omega)
  rcases hF.four (hg.image_affine F) (hi.image_affine F)
    (by rw [card_image_of_injective _ F.injective]; omega)
    (by rwa [card_lines_affine,card_image_of_injective _ F.injective]) with hd|ho
  · have h : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem _ hx)⟩
    exact Or.inl (h.nonvertex hi.1 hi.not_vertex).1
  exact Or.inr ⟨F,ho⟩

theorem odd_centred_four (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P z) (he : Odd P.card) (hm : (lines P).card+4 ≤ 2*P.card) :
    CentredEllipse P z := by
  rcases four_reduction hn hg hi hm with hd|⟨F,p,n,ho⟩
  · exact hd
  have hev := ho.four_even (hg.image_affine F) (hi.image_affine F)
    (by rw [card_image_of_injective _ F.injective]; omega)
    (by rwa [card_lines_affine,card_image_of_injective _ F.injective])
  rw [card_image_of_injective _ F.injective] at hev
  exact (Nat.not_even_iff_odd.mpr he hev).elim

theorem four_necessary (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P z) (hm : (lines P).card+4 = 2*P.card) :
    Even P.card ∨ 5 ∣ P.card := by
  rcases Nat.even_or_odd P.card with he|he
  · exact Or.inl he
  exact centred_four_necessary hg hi.1 (odd_centred_four hn hg hi he hm.le) (by omega) hm

end Directions
