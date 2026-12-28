module

public import Directions.Occupancy.Fresh
public import Directions.NearMinimum.LinearChords
public import Directions.NearMinimum.LinearCircle
public import Directions.NearMinimum.LinearUnbounded

/-!
# Counting fans with collisions and pairing opposite points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A B I : Finset ℂ} {a z D r t : ℕ}

/-- Lower bound on a union by successively charging intersections. -/
theorem union_bound (U : Finset ℂ) (F : ℂ → Finset ℂ)
    (ha : ∀ p ∈ I, a ≤ (F p).card+t)
    (ht : ∀ p ∈ I, (F p ∩ U).card ≤ t)
    (hr : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → (F p ∩ F q).card ≤ r) :
    2*(U.card + I.card*a) ≤ 2*(U ∪ I.biUnion F).card + 4*I.card*t + I.card*I.card*r := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have hi := subset_insert p I
    have h₁ := ih (fun _ h => ha _ (hi h)) (fun _ h => ht _ (hi h))
      (fun _ h _ h' => hr _ (hi h) _ (hi h'))
    have h₂ : (F p ∩ I.biUnion F).card ≤ I.card*r := by
      have hsub : F p ∩ I.biUnion F ⊆ I.biUnion (fun q => F p ∩ F q) := by
        intro x hx
        obtain ⟨hx,hx'⟩ := mem_inter.mp hx
        obtain ⟨q,hq,hx'⟩ := mem_biUnion.mp hx'
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hx,hx'⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun q hq =>
        hr p (mem_insert_self ..) q (hi hq) (fun he => hp (he.symm ▸ hq))))
    have h₃ : (F p ∩ (U ∪ I.biUnion F)).card ≤ t + I.card*r := by
      rw [inter_union_distrib_left]
      exact (card_union_le ..).trans (Nat.add_le_add (ht _ (mem_insert_self ..)) h₂)
    have h₄ := card_union_add_card_inter (F p) (U ∪ I.biUnion F)
    rw [biUnion_insert,union_left_comm,card_insert_of_notMem hp]
    linarith only [h₁,h₃,h₄,ha p (mem_insert_self ..),Nat.zero_le r]

/-- Bounds to be supplied by the two kinds of grids. -/
structure Intersections (A B : Finset ℂ) (D : ℕ) : Prop where
  chord : ∀ p ∈ B, 8*D*(old A p).card ≤ (codes A).card
  double : ∀ p ∈ B, ∀ q ∈ B, p^2 ≠ q^2 →
    8*D^2*(shared A p q).card ≤ (codes A).card

theorem scaled_loss (hi : a ≤ 2*D) :
    2*(4*a*(z/(8*D)) + a*a*(z/(8*D^2))) ≤ 3*z := by
  have h₁ := Nat.mul_le_mul_right (z/(8*D)) hi
  have h₂ := Nat.mul_le_mul_right (z/(8*D^2)) (Nat.mul_le_mul hi hi)
  linarith only [h₁,h₂,Nat.div_mul_le_self z (8*D),Nat.div_mul_le_self z (8*D^2)]

/-- Different preimages of a direction give a chord of the core.
Thus any collision costs at most one point per old direction. -/
theorem fan_loss (hg : General A) {p : ℂ} (hp : p ∉ A) :
    A.card ≤ (A.image (fan p)).card + (old A p).card := by
  let B := A.filter fun x => fan p x ∈ codes A
  let U := A.filter fun x => fan p x ∉ codes A
  have ho : B.image (fan p) = old A p := by
    ext d
    simp [old,B]
    grind
  have h₁ : B.card ≤ 2*(old A p).card := by
    rw [←ho]
    apply card_le_mul_card_image
    intro d _
    apply le_trans (card_le_card _) (hg.fibre_le_two p d)
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,fun e => hp (e ▸ (mem_filter.mp hx).1),hd⟩
  have hi : Set.InjOn (fan p) ↑U := by
    intro x hx y hy h
    by_contra hn
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hy).1
    apply he
    rw [fan_chord (p := p) (x := x) (y := y) (fun e => hp (e ▸ hx)) (fun e => hp (e ▸ hy)) hn h]
    exact code_sub_mem hy hx (Ne.symm hn)
  have hu : U.image (fan p) ⊆ A.image (fan p) \ old A p := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx,fun h => hx' (mem_inter.mp h).2⟩
  have h₂ := card_le_card hu
  rw [card_image_of_injOn hi,card_sdiff_of_subset (show old A p ⊆ A.image (fan p)
    from inter_subset_left)] at h₂
  have h₃ : B.card + U.card = A.card := card_filter_add_card_filter_not (s := A) (fun x => fan p x ∈ codes A)
  have h₄ : (old A p).card ≤ (A.image (fan p)).card := card_le_card inter_subset_left
  omega

def symmetry (p : ℂ) := p^2

theorem Intersections.gain (h : Intersections A B D) (hd : 0 < D)
    (hg : General A) (hs : A ⊆ P) (hb : B ⊆ P \ A)
    (hi : I ⊆ B) (hu : Set.InjOn symmetry ↑I) (hc : I.card ≤ 2*D) :
    (codes A).card + 4*I.card*A.card ≤ 4*(codes P).card := by
  let F (p : ℂ) := A.image (fan p)
  have he (p) (hp : p ∈ I) : p ∈ P ∧ p ∉ A := mem_sdiff.mp (hb (hi hp))
  have ht (p) (hp : p ∈ I) : (F p ∩ codes A).card ≤ (codes A).card/(8*D) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.chord _ (hi hp)
  have ha (p) (hp : p ∈ I) : A.card ≤ (F p).card + (codes A).card/(8*D) :=
    (fan_loss hg (he p hp).2).trans (Nat.add_le_add_left (ht p hp) _)
  have hr (p) (hp : p ∈ I) (q) (hq : q ∈ I) (hn : p ≠ q) :
      (F p ∩ F q).card ≤ (codes A).card/(8*D^2) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.double _ (hi hp) _ (hi hq) (fun he => hn (hu hp hq he))
  have hsub : codes A ∪ I.biUnion F ⊆ codes P := by
    refine union_subset (codes_mono hs) ?_
    intro d hh
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact code_sub_mem (hs hx) (he _ hp).1 (fun h => (he _ hp).2 (h ▸ hx))
  linarith only [union_bound _ _ ha ht hr,card_le_card hsub,scaled_loss (z := (codes A).card) hc]

theorem representatives (B : Finset ℂ) (ha : a ≤ (B.image symmetry).card) :
    ∃ I ⊆ B, Set.InjOn symmetry ↑I ∧ I.card = a := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq ha
  choose! f hf using fun d (hd : d ∈ U) => mem_image.mp (hu hd)
  have hi : Set.InjOn f ↑U := fun _ hx _ hy he =>
    (hf _ hx).2.symm.trans ((congrArg symmetry he).trans (hf _ hy).2)
  refine ⟨U.image f,image_subset_iff.mpr (fun _ hd => (hf _ hd).1),?_,(card_image_of_injOn hi).trans hc⟩
  intro p hp q hq he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  obtain ⟨e,he',rfl⟩ := mem_image.mp hq
  exact congrArg f ((hf _ hd).2.symm.trans (he.trans (hf _ he').2))

theorem Intersections.few (h : Intersections A B D) (hd : 0 < D)
    (hg : General A) (hs : A ⊆ P) (hb : B ⊆ P \ A)
    (hl : 2*P.card ≤ 3*A.card) (hm : (codes P).card ≤ D*P.card)
    (hz : 16*D^2 < (codes A).card) (hx : P.card ≤ A.card + 2*(B.image symmetry).card + 1) :
    (B.image symmetry).card < D := by
  have h₁ : (B.image symmetry).card < 2*D := by
    by_contra! hh
    obtain ⟨I,hi,hu,hc⟩ := representatives B hh
    have hh' := h.gain hd hg hs hb hi hu hc.le
    rw [hc] at hh'
    linarith only [hh',hm,Nat.mul_le_mul_left D hl,hz,Nat.zero_le (D*A.card),Nat.zero_le (D^2)]
  by_contra! hh
  obtain ⟨I,hi,hu,hc⟩ := representatives B hh
  have hh' := h.gain hd hg hs hb hi hu (by omega)
  rw [hc] at hh'
  have hh₁ : P.card ≤ A.card+4*D := by omega
  linarith only [hh',hm,Nat.mul_le_mul_left D hh₁,hz]

theorem size_of_core (hg : General A) (hs : A ⊆ P) (hd : 2 ≤ D)
    (ha : 6000000*D^7 ≤ A.card) (hl : 2*P.card ≤ 3*A.card) (hm : (codes P).card ≤ D*P.card) :
    Size D A.card (codes A).card := by
  have he := Nat.one_le_pow 7 D (by omega)
  refine ⟨hd,ha,?_,(card_le_card (codes_mono hs)).trans (hm.trans ?_)⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
    have hx : (A.erase p).image (fan p) ⊆ codes A := by
      intro d hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact code_sub_mem (mem_erase.mp hx).2 hp (mem_erase.mp hx).1
    have hc := card_le_card hx
    rw [card_image_of_injOn (hg.fan_injective hp (erase_subset ..)
      (notMem_erase _ _))] at hc
    have := card_erase_add_one hp
    omega
  linarith only [Nat.mul_le_mul_left D hl,Nat.zero_le (D*A.card)]

theorem pairs_card (B : Finset ℂ) :
    B.card ≤ 2*(B.image symmetry).card := by
  apply card_le_mul_card_image
  intro d hd
  obtain ⟨p,_,rfl⟩ := mem_image.mp hd
  have hs : (B.filter fun t => symmetry t = symmetry p) ⊆ {p,-p} := by
    intro t ht
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp ht).2
  exact (card_le_card hs).trans (by have := card_insert_le p ({-p} : Finset ℂ);simpa using this)

theorem Intersections.orbits (h : Intersections A ((P \ A).erase 0) D)
    (hd : 2 ≤ D) (hg : General A) (hs : A ⊆ P) (ha : 6000000*D^7 ≤ A.card)
    (hl : 2*P.card ≤ 3*A.card) (hm : (codes P).card ≤ D*P.card) :
    (((P \ A).erase 0).image symmetry).card < D := by
  let B := (P \ A).erase 0
  have he := card_sdiff_add_card_eq_card hs
  have he' : (P \ A).card ≤ B.card+1 := by unfold B;rw [card_erase_eq_ite];split <;> omega
  have hc := pairs_card B
  have hspan := (size_of_core hg hs hd ha hl hm).span
  exact h.few (by omega) hg hs (erase_subset ..) hl hm
    (by have := Nat.one_le_pow 2 D (by omega);omega) (by change P.card ≤ A.card + 2*(B.image symmetry).card + 1;omega)

theorem Intersections.loose (h : Intersections A ((P \ A).erase 0) D)
    (hd : 2 ≤ D) (hg : General A) (hs : A ⊆ P) (ha : 6000000*D^7 ≤ A.card)
    (hl : 2*P.card ≤ 3*A.card) (hm : (codes P).card ≤ D*P.card) :
    P.card ≤ A.card+2*(D-1)+1 := by
  have hr := h.orbits hd hg hs ha hl hm
  have hc := pairs_card ((P \ A).erase 0)
  have he := card_sdiff_add_card_eq_card hs
  have he' : (P \ A).card ≤ ((P \ A).erase 0).card+1 := by rw [card_erase_eq_ite];split <;> omega
  omega

theorem Intersections.exceptions (h : Intersections A ((P \ A).erase 0) D)
    (hd : 2 ≤ D) (hg : General P) (hs : A ⊆ P) (ha : 6000000*D^7 ≤ A.card)
    (hl : 2*P.card ≤ 3*A.card) (hm : (codes P).card ≤ D*P.card) :
    P.card ≤ A.card + 2*(D-1) ∧ (0 ∈ P → P.card ≤ A.card+D) := by
  let E := P \ A
  let B := E.erase 0
  have hs' : B ⊆ P \ A := erase_subset ..
  have hb : B ⊆ P := hs'.trans sdiff_subset
  have h₀ : 0 ∉ B := notMem_erase _ _
  have he : E.card + A.card = P.card := card_sdiff_add_card_eq_card hs
  have he' : E.card ≤ B.card+1 := by unfold B;rw [card_erase_eq_ite];split <;> omega
  have hc := pairs_card B
  have hh : (B.image symmetry).card < D := h.orbits hd (hg.mono hs) hs ha hl hm
  by_cases hz : 0 ∈ P
  · have hi : Set.InjOn symmetry ↑B := by
      intro x hx y hy hxy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with he|he
      · exact he
      exact hg.fan_injective hz hb h₀ hx hy (by simp only [fan,sub_zero,he,code_neg])
    rw [card_image_of_injOn hi] at hh
    exact ⟨by omega,fun _ => by omega⟩
  have hn : 0 ∉ E := fun h => hz (mem_sdiff.mp h).1
  rw [show B = E by exact erase_eq_of_notMem hn] at hc hh
  exact ⟨by omega,fun h => (hz h).elim⟩

end LinearBound

end Directions
