module

public import Addenda.Angles.AngleFlatFreeRank

/-!
# Sharp period in each possible dimension of the marked table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

theorem tied_eq (hu : tied 0 f N u) (hn : 0<N)
    (ht : |t|≤2) (he : f i₁+f i₂=f i₃+f i₄+t) :
    fractions N u i₁+fractions N u i₂=fractions N u i₃+fractions N u i₄+t := by
  have hh := hu.2 _ _ _ _ _ ht he
  exact le_antisymm ((grid_le hn).mpr hh.ge)
    (not_lt.mp (mt (grid_lt hn).mp (by rw [hh];exact lt_irrefl _)))

theorem read_chain (hc : chainStart r f) (hu : tied 0 f N u) (hn : 0<N)
    (i : Fin (n+1)) (hi : i.val≤r) : fractions N u i=ladder i := by
  induction i using Fin.induction with
  | zero => rw [normalize_eq_zero N u hu.1,ladder_zero]
  | succ i ih =>
    rw [Fin.val_succ] at hi
    let t : ℤ := if i.val=0 then 1 else 0
    have ht : |t|≤2 := by unfold t;split <;> decide
    have h : f i.succ+f i.succ=f i.castSucc+f 0+t := by
      rw [hc i.succ hi,hc i.castSucc (by simpa using (show i.val≤r by omega)),hc 0 (by simp)]
      exact ladder_step i
    have he := tied_eq hu hn ht h
    rw [ih (by simp;omega),normalize_eq_zero N u hu.1,←ladder_zero] at he
    have hv : ladder i.succ+ladder i.succ=ladder i.castSucc+ladder 0+t := ladder_step i
    linarith

theorem chain_cost (hr : r≤n) (hc : chainStart r f) : 2^r≤period 0 f := by
  obtain ⟨v,hv⟩ := index_tied 0 f
  let e := Fin.castLEEmb (Nat.succ_le_succ hr)
  apply ladder_min (z:=v ∘ e) (period_pos 0 f)
  ext i
  have h := read_chain hc hv (period_pos 0 f) (e i) (show i.val≤r by omega)
  have he : ladder (e i)=ladder i := by
    have h₀ : e 0=0 := rfl
    have h₁ : e i=0 ↔ i=0 := by rw [←h₀,e.injective.eq_iff]
    simp only [ladder,h₁,show (e i).val=i.val from rfl]
  exact he.symm.trans h.symm

theorem sharp (hr : r≤n) :
    ∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      degrees f=n-r ∧ period 0 f=2^r := by
  obtain ⟨f,hf,hi,hc,hb⟩ := reached n r
  have ha := (chain_cost hr hc).trans (period_power hf.1)
  have he := Nat.le_antisymm hb ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ha)
  exact ⟨f,hf,hi,by rw [degrees_eq,he],
    le_antisymm ((period_power hf.1).trans (by rw [he])) (chain_cost hr hc)⟩

end AngleFlat

end Directions
