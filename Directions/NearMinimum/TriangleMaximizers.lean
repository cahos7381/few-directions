module

public import Directions.NearMinimum.LevelRowsEquiv

/-!
# Classifying the point sets that attain the exact capacity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews CompleteViews.Board
open scoped Classical

variable {P : Finset ℂ} {d D n K B k : ℕ}

/-- The last three budgets each have exactly one affine type of point set. -/
theorem complete_triangle_top_iff (hD : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hn : gapThreshold D < P.card) :
    realizes P (topRows P.card D k) (D*P.card-k) ↔
      ∃ F : PlaneMap, P.image F=if D=2 ∧ k=1 ∧ P.card%6=5 then
        (Directions.roots (P.card+1)).erase 1 else Directions.roots P.card := by
  rw [realizes_top_iff hD hk hl hn]
  unfold modelAt puncture
  split <;> simp

theorem complete_triangle_endpoint_iff (hD : 2≤D) (hn : gapThreshold D < P.card) :
    realizes P (D*P.card) (D*P.card) ↔
      ∃ F : PlaneMap, P.image F=Directions.roots P.card := by
  obtain ⟨hl,hq⟩ := max_lt_iff.mp hn
  have ht : (D-1)*P.card+P.card=D*P.card := by rw [←add_one_mul,Nat.sub_add_cancel (by omega)]
  constructor
  · rintro ⟨I,T,cfg,hr,hc⟩
    obtain ⟨F,he,_⟩ := (complete_triangle_polygon_iff cfg.gen cfg.proper cfg.unique hD
      (by omega) hl).mp hc
    exact ⟨F,he⟩
  rintro ⟨F,hF⟩
  obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain (by omega : 7≤P.card) (by omega : D+2≤P.card)
  have hw : realizes (Directions.roots P.card) (D*P.card) (D*P.card) := ⟨I,T,cfg,hi,hc.le⟩
  rw [←hF] at hw
  simpa only [image_affine_symm] using hw.move F.symm

/-- On a constant interval, all available classes and their costs form an exact test. -/
theorem complete_triangle_level_iff (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hc : B+4 ≤ (d+1)*P.card) :
    realizes P (d*P.card) B ↔
      ∃ (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1) (S : Finset (ℂˣ × ℂˣ)),
        S ⊆ options (points (Duo.circle hu)) ∧ S.card=d ∧ bill (points (Duo.circle hu)) S≤B := by
  constructor
  · rintro ⟨I,T,cfg,hr,hk⟩
    obtain ⟨F,hu,_,S,hs,he,hh⟩ := flat_form cfg hd hn hr
      ((Nat.add_le_add_right hk 4).trans hc)
    exact ⟨F,hu,S,hs,he,hh.le.trans hk⟩
  rintro ⟨F,hu,S,hs,he,hh⟩
  obtain ⟨I,T,cfg,hr,hk⟩ := (flat_iff hd hn ((Nat.add_le_add_right hh 4).trans hc)).mpr
    ⟨F,hu,S,hs,he,rfl⟩
  exact ⟨I,T,cfg,hr,hk.le.trans hh⟩

def triangleModels (P : Finset ℂ) (D B : ℕ) : Prop :=
  if B=D*P.card then ∃ F : PlaneMap, P.image F=Directions.roots P.card
  else if B+4≤D*P.card then
    ∃ (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1) (S : Finset (ℂˣ × ℂˣ)),
      S ⊆ options (points (Duo.circle hu)) ∧ S.card=D-1 ∧ bill (points (Duo.circle hu)) S≤B
  else ∃ F : PlaneMap, P.image F=modelAt P.card (puncture P.card D (D*P.card-B))

theorem complete_triangle_maximizers (hD : 2≤D) (hn : gapThreshold D < P.card)
    (hl : (D-1)*P.card≤B) (hu : B≤D*P.card) :
    IsGreatest (feasibleRows P.card B) (triangleStep P.card D B) ∧
      (realizes P (triangleStep P.card D B) B ↔ triangleModels P D B) := by
  refine ⟨complete_triangle_staircase hD hn hl hu,?_⟩
  unfold triangleStep triangleModels
  split
  next h => subst B;exact complete_triangle_endpoint_iff hD hn
  split
  next h =>
    have he : D-1+1=D := by omega
    exact complete_triangle_level_iff (by omega : 0<D-1) (by rwa [he]) (by rwa [he])
  have ht := realizes_top_iff hD (by omega : 1≤D*P.card-B) (by omega) hn
  rwa [Nat.sub_sub_self hu] at ht

end Directions
