/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryBands

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! Each binary polynomial value gives a different interpolation in
every interval between adjacent translation parameters. -/

variable {A B : Finset ℝ} {r s d : ℕ} {q a b x : ℝ}

theorem value_move (hc : Conjugates A r q) (ha : Near A s (fun z => z+a))
    (hb : Near A s (fun z => z+b)) (hx : x∈words q d) :
    Near A (d*(s+2*r)) (fun z => z+mix (span q d) a b x) := by
  induction d generalizing x with
  | zero =>
    rw [words,mem_singleton] at hx
    subst x
    simpa [span,mix,Function.id_def] using (Near.refl A)
  | succ d ih =>
    obtain ⟨y,hy,he⟩ := mem_next.mp hx
    have hv := hc _ _ (ih hy)
    rw [span]
    rcases he with rfl|rfl
    · have h := ha.comp hv
      have h' : (fun z => z+mix (1+q*span q d) a b (q*y)) =
          (fun z => z+a) ∘ (fun z => z+q*mix (span q d) a b y) := by
        funext z; simp only [Function.comp_apply,mix]; ring
      rw [h']
      exact h.mono (by rw [Nat.succ_mul d];omega)
    have h := hb.comp hv
    have h' : (fun z => z+mix (1+q*span q d) a b (1+q*y)) =
        (fun z => z+b) ∘ (fun z => z+q*mix (span q d) a b y) := by
      funext z; simp only [Function.comp_apply,mix]; ring
    rw [h']
    exact h.mono (by rw [Nat.succ_mul d];omega)

theorem amplify (hc : Conjugates A r q) (hB : Moves A s B) (d : ℕ) :
    Moves A (d*(s+2*r)) (bands B (words q d) (span q d)) := by
  intro t ht
  obtain ⟨a,ha,b,hb,x,hx,rfl⟩ := mem_bands.mp ht
  exact value_move hc (hB _ ha) (hB _ hb) hx

theorem word_bound (hq : 1<q) (hc : Conjugates A r q) (hB : Moves A s B)
    (hk : 2*(d*(s+2*r)) < A.card) :
    (B.card-1)*((words q d).card-1) ≤ 4*(d*(s+2*r))+1 := by
  have ht := bands_count (zero q d) (fun _ hx => bounds hq hx) B
  have hu := moves_bound (amplify hc hB d) hk
  omega

theorem threshold {n : ℕ} (hn : 3 ≤ n) (hd : 2≤d)
    (hB : Moves A s B) (hs : n ≤ 3*(B.card-1))
    (hq : 1<q) (hc : Conjugates A r q) (he : 24*(s+2*r) < d*n) :
    A.card ≤ 2*(d*(s+2*r)) := by
  by_contra! hk
  have hh : n*(d*(d+1)) ≤ 3*(B.card-1) * (2*((words q d).card-1)) :=
    Nat.mul_le_mul hs (quadratic hq d)
  have h := word_bound hq hc hB hk
  have h₁ : n*(d*(d+1)) ≤ 24*d*(s+2*r)+6 := by
    calc
      _ ≤ _ := hh
      _ = 6*((B.card-1)*((words q d).card-1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ h).trans (by ring_nf;exact le_rfl)
  have h₂ := Nat.mul_lt_mul_of_pos_left he (show 0<d by omega)
  have h₃ := Nat.mul_le_mul hn hd
  nlinarith

end Words

end Boundary

end Directions.Critical
