/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDShadow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Enlarging one simplex digit per level and bounding the total volume by a telescoping sum. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open scoped Pointwise

variable {q b x : ℂ} {s n j d : ℕ} {v : Fin d → ℂ}

def cap (d s n : ℕ) := ∏ i∈range n,(s*(i+1)+d).choose d

theorem cap_pos (d s n : ℕ) : 0<cap d s n :=
  prod_pos (fun _ _ => Nat.choose_pos (by omega))

theorem cap_le (d s n : ℕ) :
    cap d s n * (d.factorial)^n ≤ ((s+d)^n * n.factorial)^d := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    have hx : (s*(n+1)+d).choose d * d.factorial ≤ ((s+d)*(n+1))^d := by
      rw [mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by nlinarith) d)
    rw [cap,prod_range_succ,pow_succ,pow_succ (s+d),Nat.factorial_succ]
    exact (show _ = (cap d s n*d.factorial^n)*((s*(n+1)+d).choose d*d.factorial) from
      mul_mul_mul_comm ..).trans_le ((Nat.mul_le_mul ih hx).trans (by
        rw [←mul_pow];exact Nat.pow_le_pow_left (le_of_eq (by ac_rfl)) d))

def steps (v : Fin d → ℂ) := insert (0:ℂ) (univ.image v)

def digit (q : ℂ) (v : Fin d → ℂ) (j : ℕ) : Fin (d+1) → ℂ :=
  Fin.cons 0 (fun i => (q⁻¹)^(j+1)*v i)

theorem digit_step (q : ℂ) (j : ℕ) (hb : b∈steps v) :
    ∃ i, digit q v j i = (q⁻¹)^(j+1)*b := by
  rcases mem_insert.mp hb with rfl | hb
  · exact ⟨0,by simp [digit]⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact ⟨i.succ,by simp [digit]⟩

theorem digit_zero (q : ℂ) (v : Fin d → ℂ) (j h : ℕ) : 0∈piece (digit q v j) h := by
  induction h with
  | zero => simp [piece_zero]
  | succ h ih => simpa [digit] using piece_step ih 0

def box (q : ℂ) (v : Fin d → ℂ) (s j : ℕ) : ℕ → Finset ℂ
  | 0 => {0}
  | n+1 => box q v s j n +
      piece (digit q v n) (s*(n+1)-1 + if n<j then 1 else 0)

theorem box_zero (q : ℂ) (v : Fin d → ℂ) (s j n : ℕ) : 0∈box q v s j n := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [box]
    exact Finset.mem_add.mpr ⟨0,ih,0,digit_zero ..,add_zero _⟩

theorem box_card (q : ℂ) (v : Fin d → ℂ) (hs : 1≤s) (j n : ℕ) :
    (box q v s j n).card ≤ cap d s n := by
  induction n with
  | zero => simp [box,cap]
  | succ n ih =>
    rw [box,cap,prod_range_succ]
    apply (card_add_le ..).trans
    apply Nat.mul_le_mul ih
    apply (piece_card ..).trans
    have hp : 0<s*(n+1) := by positivity
    exact Nat.choose_le_choose _ (by split <;> omega)

theorem saturated (q : ℂ) (v : Fin d → ℂ) (s : ℕ) (hj : n≤j) :
    box q v s j n=box q v s n n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [box,box,ite_eq_left (show n<j by omega),ite_eq_left (by omega : n<n+1),
      ih (show n≤j by omega),ih (by omega : n≤n+1)]

theorem expose (q : ℂ) (v : Fin d → ℂ) (s : ℕ) (hj : j<n) :
    ∃ X : Finset ℂ, box q v s j n=X+piece (digit q v j) (s*(j+1)-1) ∧
      box q v s (j+1) n=X+piece (digit q v j) (s*(j+1)-1+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [box,box]
    by_cases he : j=n
    · subst j
      rw [ite_eq_left (by omega : n<n+1),ite_eq_right (by omega : ¬n<n),
        add_zero,saturated q v s (Nat.le_succ n)]
      exact ⟨_,rfl,rfl⟩
    obtain ⟨X,hx,hy⟩ := ih (by omega)
    rw [hx,hy,ite_eq_right (by omega : ¬n<j),ite_eq_right (by omega : ¬n<j+1)]
    exact ⟨_,add_right_comm ..,add_right_comm ..⟩

theorem box_step (hx : x∈box q v s j n) (hj : j<n) (hb : b∈steps v) :
    x+(q⁻¹)^(j+1)*b∈box q v s (j+1) n := by
  obtain ⟨X,h₁,h₂⟩ := expose q v s hj
  obtain ⟨i,hi⟩ := digit_step q j hb
  rw [h₁] at hx
  rw [h₂,←hi]
  obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨_,hy,_,piece_step hz i,(add_assoc ..).symm⟩

theorem growth (q : ℂ) (v : Fin d → ℂ) (hs : 1≤s) (hj : j<n) :
    s*(j+1)*(box q v s (j+1) n).card ≤ (s*(j+1)+d)*(box q v s j n).card := by
  obtain ⟨X,h₁,h₂⟩ := expose q v s hj
  rw [h₁,h₂]
  have h := shadow X (digit q v j) (s*(j+1)-1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hs (Nat.succ_pos j))] at h ⊢
  exact h

def mass (q : ℂ) (v : Fin d → ℂ) (s n : ℕ) :=
  ∑ j∈range n,(box q v s j n).card

theorem mass_pos (q : ℂ) (v : Fin d → ℂ) (s : ℕ) (hn : 1≤n) : 0<mass q v s n :=
  sum_pos (fun _ _ => card_pos.mpr ⟨_,box_zero ..⟩) ⟨0,mem_range.mpr hn⟩

theorem mass_le (q : ℂ) (v : Fin d → ℂ) (hs : 1≤s) (n : ℕ) :
    mass q v s n ≤ n*cap d s n := by
  apply le_trans (sum_le_sum fun j _ => box_card q v hs j n)
  rw [sum_const,card_range,smul_eq_mul]

theorem telescope (q : ℂ) (v : Fin d → ℂ) (hs : 1≤s) (hj : j≤n) :
    s*j*(box q v s j n).card ≤ (s+d)*(∑ i∈range j, (box q v s i n).card) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    linarith only [growth q v hs (show j<n by omega),ih (by omega)]

end TaperD

end ComplexGap

end Directions.Critical
