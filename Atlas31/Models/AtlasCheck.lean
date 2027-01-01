/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasDirection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A direction certificate and a self-contained fallback search. -/

namespace Atlas

open Complex

variable {P Q : Finset ℂ} {F : PlaneMap} {x y z w : ℂ} {D : Finset ℂ}
  {A B : Finset ℝ} {d : ℕ} {p q u v : V} {W : List (List V)} {R S : List V}

/-- Each number indexes one of the direction representatives. -/
structure Plan where
  reps : List V
  hit : List ℕ
  deriving Repr

def testHit (d : ℕ) (R : List V) (p : V) (n : ℕ) : Bool :=
  match R[n]? with
  | none => false
  | some q => p.live d && p.parallel d q

def hits (d : ℕ) (R : List V) : List V → List ℕ → Bool
  | [], [] => true
  | p :: S, n :: L => testHit d R p n && hits d R S L
  | _, _ => false

def checkPlan (d : ℕ) (W : List (List V)) (B : Plan) : Bool :=
  let S := W.flatten
  B.reps.length ≤ 2 * S.length && B.reps.all (V.live d) &&
    obstruction d S && triple d S && hits d B.reps (bundle S) B.hit

def lookup (d : ℕ) (R : List V) (p : V) : ℕ :=
  R.findIdx (V.parallel d p)

/-- A direct search is convenient on short lists. A supplied plan proves
the same conclusion with fewer equality tests. -/
def search (d : ℕ) (S : List V) : Plan :=
  let L := bundle S
  let R := L.foldl (fun acc p => if acc.any (V.parallel d p) then acc else p :: acc) []
  ⟨R,L.map (lookup d R)⟩

def check (d : ℕ) (W : List (List V)) : Bool :=
  checkPlan d W (search d W.flatten)

def directions (d : ℕ) (R : List V) : Finset ℂ := (R.map (fun q => code (q.eval d))).toFinset

theorem testHit_sound {n : ℕ} (hr : R.all (V.live d) = true)
    (h : testHit d R p n = true) :
    p.good = true ∧ p.eval d ≠ 0 ∧ code (p.eval d) ∈ directions d R := by
  unfold testHit at h
  split at h
  · contradiction
  next q he =>
    obtain ⟨hn,hq⟩ := List.getElem?_eq_some_iff.mp he
    have hm := List.mem_of_getElem hq
    have h₁ := V.live_sound (List.all_eq_true.mp hr q hm)
    obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp h
    have h₂ := V.live_sound hp
    have he' := (code_eq_iff_det h₂ h₁).mpr (V.parallel_sound he)
    exact ⟨(Bool.and_eq_true_iff.mp hp).1,h₂,
       List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,he'.symm⟩)⟩

theorem hits_sound {L : List ℕ} (hr : R.all (V.live d) = true)
    (h : hits d R S L = true) :
    ∀ p ∈ S, p.good = true ∧ p.eval d ≠ 0 ∧ code (p.eval d) ∈ directions d R := by
  induction S generalizing L with
  | nil => simp
  | cons p S ih =>
    cases L with
    | nil => simp [hits] at h
    | cons n L =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show testHit d R p n && hits d R S L = true from h)
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact testHit_sound hr ha
      exact ih hb _ h

theorem valid_plan {B : Plan} (h : checkPlan d W B = true) :
    Critical (points d W) ∧ ¬ FourFamilies (points d W) ∧
      (points d W).card = 2*W.flatten.length + 1 := by
  simp only [checkPlan,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hr⟩,ho⟩,ht⟩,hh⟩ := h
  have hs : Covers d (directions d B.reps) W.flatten := hits_sound hr hh
  have hc : (directions d B.reps).card ≤ 2*W.flatten.length := by
    apply (List.toFinset_card_le _).trans
    rwa [List.length_map]
  have hp := hs.critical hc ho
  obtain ⟨x,y,hF⟩ := obstruction_sound ho
  exact ⟨hp,hF.exclude (balanced_doubled _) hp (triple_sound ht),hs.size⟩

theorem valid (h : check d W = true) :
    Critical (points d W) ∧ ¬ FourFamilies (points d W) ∧
      (points d W).card = 2*W.flatten.length + 1 :=
  valid_plan (B := search d W.flatten) h

end Atlas


end Directions.Critical
