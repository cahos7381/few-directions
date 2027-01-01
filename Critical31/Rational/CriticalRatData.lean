/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatTable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The six exact arithmetic searches, with small input trees from RationalPlan.py. -/

namespace IndexedSpokes

namespace RatWindow

def ba44_goal : List (V × V) := [(⟨-2,3,1⟩,⟨-5,7,4⟩)]
def ba44_plan : Plan := .step [
  (⟨-2,3,1⟩,.step [
    (⟨-5,7,4⟩,.done),
    (⟨-1,1,2⟩,.step [])]),
  (⟨-5,7,4⟩,.step [
    (⟨-1,1,2⟩,.step [
      (⟨-3,1,4⟩,.step [])])]),
  (⟨-1,1,2⟩,.step [])]
theorem ba44_ok : verify ba44_goal 6 (initial ⟨-1,3,4⟩ ⟨-1,2,1⟩) 4 ba44_plan = true := by
  decide +kernel

def ba34_goal : List (V × V) := [(⟨-8,7,3⟩,⟨-5,4,3⟩),(⟨-1,1,1⟩,⟨-8,7,3⟩)]
def ba34_plan : Plan := .step [
  (⟨-8,7,3⟩,.step [
    (⟨-5,4,3⟩,.done),
    (⟨-2,1,3⟩,.step [])]),
  (⟨-5,4,3⟩,.step [
    (⟨-2,1,3⟩,.step [])]),
  (⟨-1,1,1⟩,.step [
    (⟨-8,7,3⟩,.done),
    (⟨-5,4,3⟩,.step [
      (⟨-2,1,3⟩,.step [])]),
    (⟨-2,1,3⟩,.step [])]),
  (⟨-2,1,3⟩,.step [])]
theorem ba34_ok : verify ba34_goal 6 (initial ⟨-1,2,3⟩ ⟨-4,5,3⟩) 4 ba34_plan = true := by
  decide +kernel

def ba24_goal : List (V × V) := []
def ba24_plan : Plan := .step [
  (⟨-4,1,1⟩,.step [])]
theorem ba24_ok : verify ba24_goal 6 (initial ⟨-1,1,2⟩ ⟨-2,1,1⟩) 4 ba24_plan = true := by
  decide +kernel

def ba26_goal : List (V × V) := []
def ba26_plan : Plan := .step [
  (⟨-7,4,1⟩,.step [
    (⟨-2,1,1⟩,.step [])]),
  (⟨-5,3,2⟩,.step [
    (⟨-12,7,1⟩,.step [
      (⟨-7,4,1⟩,.step [
        (⟨-2,1,1⟩,.step [])])]),
    (⟨-7,4,1⟩,.step [
      (⟨-2,1,1⟩,.step [])]),
    (⟨-2,1,1⟩,.step [])]),
  (⟨-2,1,1⟩,.step [])]
theorem ba26_ok : verify ba26_goal 6 (initial ⟨-1,1,2⟩ ⟨-3,2,1⟩) 4 ba26_plan = true := by
  decide +kernel

def aa31_goal : List (V × V) := [(⟨-3,5,1⟩,⟨-2,3,1⟩)]
def aa31_plan : Plan := .step [
  (⟨-3,5,1⟩,.step [
    (⟨-3,4,1⟩,.step [
      (⟨-1,1,1⟩,.step [])]),
    (⟨-2,3,1⟩,.done),
    (⟨-1,1,1⟩,.step [])]),
  (⟨-2,3,1⟩,.step [
    (⟨-1,1,1⟩,.step [])]),
  (⟨-1,1,1⟩,.step [])]
theorem aa31_ok : verify aa31_goal 6 (initial ⟨-1,3,1⟩ ⟨-1,2,1⟩) 4 aa31_plan = true := by
  decide +kernel

def aa41_goal : List (V × V) := [(⟨-3,8,1⟩,⟨-2,5,1⟩)]
def aa41_plan : Plan := .step [
  (⟨-5,14,1⟩,.step [
    (⟨-3,8,1⟩,.step [
      (⟨-1,2,1⟩,.step [])])]),
  (⟨-3,8,1⟩,.step [
    (⟨-3,7,1⟩,.step [
      (⟨-1,2,1⟩,.step [
        (⟨-1,1,1⟩,.step [])])]),
    (⟨-2,5,1⟩,.done),
    (⟨-1,2,1⟩,.step []),
    (⟨-1,2,3⟩,.step [])]),
  (⟨-2,5,1⟩,.step [
    (⟨-1,1,1⟩,.step []),
    (⟨-1,2,1⟩,.step [
      (⟨-2,3,1⟩,.step [
        (⟨-1,1,1⟩,.step [])]),
      (⟨-1,1,1⟩,.step [])])]),
  (⟨-1,2,1⟩,.step [
    (⟨-1,1,1⟩,.step [])]),
  (⟨-1,2,3⟩,.step [])]
theorem aa41_ok : verify aa41_goal 6 (initial ⟨-1,4,1⟩ ⟨-1,3,1⟩) 4 aa41_plan = true := by
  decide +kernel

end RatWindow

end IndexedSpokes

end Directions.Critical
