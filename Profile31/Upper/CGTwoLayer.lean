/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoStrings
public import Profile31.Upper.CGTwoWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! One level of the two-height construction and its translation bounds. -/

namespace ComplexGap

namespace Two

variable {S : Finset Chart} {q : ℂ} {n H d : ℕ} {v : Fin d → ℂ} {z : Chart}

def Left (S : Finset Chart) (q : ℂ) := ∀ z∈S,z.1=1 ∨ z.1=q

def shift (z : Chart) : Chart := (1,z.2/z.1)

namespace Data

variable (D : Data S q v)

/-- Dividing each vector by q reserves a digit for the unit-height translations. -/
def seed (n H : ℕ) :=
  sums (fun i => v i/q) (digits (D.C*H) q (n+D.C))

def cap (n H : ℕ) := (digits (D.C*H) q (n+D.C)).card^d

theorem card_seed (n H : ℕ) : (D.seed n H).card ≤ D.cap n H := sums_card _ _

theorem alphabet (hH : 1≤H) : 2≤D.C*H := D.hc.trans (Nat.le_mul_of_pos_right _ hH)

theorem seed_zero (n : ℕ) (hH : 1≤H) : 0∈D.seed n H :=
  sums_zero _ (digit_zero (D.alphabet hH) _ _)

theorem cap_pos (n : ℕ) (hH : 1≤H) : 1≤D.cap n H :=
  (card_pos.mpr ⟨_,D.seed_zero n hH⟩).trans_le (D.card_seed _ _)

theorem moves (hq : q≠0) (hs : Left S q) (hz : z∈S) (hH : 1≤H) {j : ℕ} (hj : j<n) :
    Moves (D.seed n H) ((D.seed n H).card/(D.C*H))
      (D.P.image ((q^j/z.1)*·)) := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨i,m,hm,rfl⟩ := D.letter _ hp
  obtain ⟨l,hl,he⟩ : ∃ l<n+D.C, q^j/z.1*(q^m*v i)=q^l*(v i/q) := by
    rcases hs _ hz with hu | hu
    · refine ⟨j+m+1,by omega,?_⟩
      rw [hu,div_one,pow_succ,pow_add,mul_assoc,mul_assoc,mul_div_cancel₀ _ hq]
    refine ⟨j+m,by omega,?_⟩
    rw [hu,pow_add]
    field_simp
  rw [he]
  have hh := D.alphabet hH
  refine ⟨add_left_injective _,(Nat.le_div_iff_mul_le (by omega : 0<D.C*H)).mpr ?_⟩
  rw [mul_comm]
  exact sums_boundary (fun i => v i/q) i q _ hl

theorem inner (hq : q≠0) (hs : Left S q) (hz : z∈S) (hH : 1≤H)
    {u : ℂ} (hu : u∈AnyFill.levels q n) :
    H * ((D.seed n H).image (·+1*(shift z).2/u) \ D.seed n H).card ≤ (D.seed n H).card := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have ht := (scale_word (D.words z hz) (q^j/z.1)).shift
    (D.moves hq hs hz hH (mem_range.mp hj))
  have he : 1*(shift z).2/(q^j)⁻¹=q^j/z.1*z.2 := by
    simp only [shift,one_mul,div_eq_mul_inv,inv_inv]
    ac_rfl
  rw [he]
  apply (Nat.mul_le_mul_left H ht.2).trans
  rw [←mul_assoc,mul_comm H D.C]
  exact Nat.mul_div_le _ _

def shell (hq : q≠0) (hs : Left S q) (hn : 1≤n) (hH : 1≤H) :
    Algebraic.Block (S.image shift) H := by
  refine ⟨AnyFill.levels q n,D.seed n H,1,one_ne_zero,AnyFill.start q hn,D.seed_zero n hH,
    ?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact inv_ne_zero (pow_ne_zero _ hq)
  · intro w hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    simp [shift]
  intro w hw u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  exact D.inner hq hs ha hH hu

end Data

end Two

end ComplexGap

end Directions.Critical
