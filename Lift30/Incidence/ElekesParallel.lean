/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesSample
/-!
# A nondegenerate conic or many parallel collinear triples
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open scoped ComplexConjugate

variable {P X : Finset ℂ} {k D L : ℕ} {p q d : ℂ}

def normalPair (d : ℂ) : ℝ × ℝ :=
  if d.re = 1 then (-d.im,1+d.re) else (1-d.re,-d.im)

theorem normalPair_ne (d : ℂ) : (normalPair d).1 ≠ 0 ∨ (normalPair d).2 ≠ 0 := by
  by_cases h : d.re = 1
  · right
    simp [normalPair,h]
  exact Or.inl (by simp [normalPair,h,sub_ne_zero.mpr (Ne.symm h)])

def normalLevel (d p : ℂ) : ℝ := (normalPair d).1*p.re+(normalPair d).2*p.im

theorem normalLevel_eq (hpq : p ≠ q) (he : code (p-q) = d) :
    normalLevel d p = normalLevel d q := by
  have hne : conj (p-q) ≠ 0 := by
    rw [← map_zero (starRingEnd ℂ)]
    exact (starRingEnd ℂ).injective.ne (sub_ne_zero.mpr hpq)
  have hx := (div_eq_iff hne).mp he
  by_cases h : d.re = 1
  · have hi := congrArg Complex.im hx
    simp only [normalLevel,normalPair,ite_eq_left h,mul_im,conj_im,conj_re,sub_re,sub_im] at hi ⊢
    linarith
  have hr := congrArg Complex.re hx
  simp only [normalLevel,normalPair,ite_eq_right h,mul_re,conj_im,conj_re,sub_re,sub_im] at hr ⊢
  linarith

def parallelLine (P : Finset ℂ) (d : ℂ) (c : ℝ) := P.filter fun p => normalLevel d p = c

def richLevels (P : Finset ℂ) (d : ℂ) :=
  (P.image (normalLevel d)).filter fun c => 3 ≤ (parallelLine P d c).card

theorem lineTriples_cover (P : Finset ℂ) :
    lineTriples P ⊆ (codes P).biUnion fun d =>
       (richLevels P d).biUnion fun c => (parallelLine P d c).powersetCard 3 := by
  intro X hx
  obtain ⟨hs,hc,hg⟩ := mem_lineTriples.mp hx
  obtain ⟨p,q,r,hpq,hpr,_,rfl⟩ := card_eq_three.mp hc
  rw [coe_insert,coe_insert,coe_singleton,collinear_iff_code hpq hpr] at hg
  let d := code (q-p)
  have hp : p ∈ P := hs (by simp)
  have hq : q ∈ P := hs (by simp)
  have hr : r ∈ P := hs (by simp)
  have h : {p,q,r} ⊆ parallelLine P d (normalLevel d p) := by
    refine insert_subset (mem_filter.mpr ⟨hp,rfl⟩) (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    · exact mem_filter.mpr ⟨hq,normalLevel_eq hpq.symm rfl⟩
    exact mem_filter.mpr ⟨hr,normalLevel_eq hpr.symm hg.symm⟩
  refine mem_biUnion.mpr ⟨d,code_sub_mem hq hp hpq.symm,mem_biUnion.mpr
    ⟨normalLevel d p,mem_filter.mpr ⟨mem_image_of_mem _ hp,?_⟩,mem_powersetCard.mpr ⟨h,hc⟩⟩⟩
  exact hc.ge.trans (card_le_card h)

theorem lineTriples_upper (P : Finset ℂ)
    (hk : ∀ d ∈ codes P, (richLevels P d).card ≤ k)
    (hl : ∀ d ∈ codes P, ∀ c ∈ richLevels P d, (parallelLine P d c).card ≤ L) :
    (lineTriples P).card ≤ (lines P).card*(k*L.choose 3) := by
  rw [card_lines]
  refine (card_le_card (lineTriples_cover P)).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  refine card_biUnion_le.trans ?_
  apply le_trans _ (Nat.mul_le_mul_right _ (hk d hd))
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c hc
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ (hl d hd c hc)

def ParallelRich (P : Finset ℂ) (k L : ℕ) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ((∃ c : ℝ, L < (P.filter fun z => a*z.re+b*z.im = c).card) ∨
    ∃ C : Finset ℝ, k < C.card ∧ ∀ c ∈ C, 3 ≤ (P.filter fun z => a*z.re+b*z.im = c).card)

theorem LinearChief.parallel (h : LinearChief) (hd : 2 ≤ D) (k L : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ArbitraryChief P D ∨ ParallelRich P k L := by
  let r := 2*D*(k*L.choose 3)
  obtain ⟨N,hN⟩ := h.triple_bound hd (show 0 < r+1 by omega)
  refine ⟨N,?_⟩
  intro P hn hm
  by_cases ha : ParallelRich P k L
  · exact Or.inr ha
  have hk (d : ℂ) (_ : d ∈ codes P) : (richLevels P d).card ≤ k := by
    by_contra! hx
    exact ha ⟨_,_,normalPair_ne d,Or.inr ⟨richLevels P d,hx,
      fun _ hc => (mem_filter.mp hc).2⟩⟩
  have hl (d : ℂ) (_ : d ∈ codes P) (c : ℝ) (_ : c ∈ richLevels P d) :
      (parallelLine P d c).card ≤ L := by
    by_contra! hx
    exact ha ⟨_,_,normalPair_ne d,Or.inl ⟨c,hx⟩⟩
  left
  apply hN P hn hm
  calc
    _ ≤ 2*(D*P.card*(k*L.choose 3)) := Nat.mul_le_mul_left _
      ((lineTriples_upper P hk hl).trans (Nat.mul_le_mul_right _ hm))
    _ = r*P.card := by unfold r; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_succ r).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (r+1)))

end Directions.BandGap.Lift

