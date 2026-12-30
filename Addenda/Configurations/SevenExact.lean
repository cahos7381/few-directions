module

public import Addenda.Configurations.SevenDichotomy

/-!
# Descent for the four-vertex case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


theorem restore (ha : a ≠ 0) (hf : linked S (fun i => φ i / a) K) : linked S φ K := by
  intro T hs hn
  obtain ⟨i,hi,j,hj,he⟩ := hf T hs (by rw [←sum_div];exact div_ne_zero hn ha)
  rw [div_pow,div_pow] at he
  exact ⟨i,hi,j,hj,(div_left_inj₀ (pow_ne_zero _ ha)).mp he⟩

theorem normalized (hs : single X p r 210) (hx : x ∈ X)
    (hn : p*x ≠ 0) (ht : moment X p r = 0) (hc : X.card = 4) :
    Row (marks X) (fun i => val p r i / (p*x)) := by
  refine ⟨by rw [mark_size,hc],?_,by rw [←sum_div,Atoms.total,ht,zero_div]⟩
  rintro ⟨y,b⟩ hy
  obtain ⟨h₁,h₂⟩ := hs _ hx _ (mem_marks.mp hy)
  rw [mem_roots (by decide : 0 < 210),div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)]
  cases b
  · simpa [Atoms.val,mon] using h₂.symm
  simpa [Atoms.val,mon] using h₁.symm

theorem reduce (q : Scene O A X u h) (hn : ∀ x ∈ X, ¬pivot X (code u) x)
    (hc : linked (marks X) (val (code u) (productOf X)) K) : small X (code u) K := by
  have b : Block X (code u) (productOf X) h K :=
    ⟨q.pos,Or.inr hc,q.poly,q.old,products q.pos q.poly,q.whole,(q.four hn).minimal⟩
  have hs := b.dichotomy.resolve_right (fun ⟨_,ht⟩ => q.no_transversal ht)
  intro x hx
  have h₁ := power_base hs hx (q.nz hx)
  rw [power_product hs hx q.code_nz,q.size] at h₁
  rw [bounded,←pow_mul,mul_comm 2,pow_mul]
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero K (q.nz hx)))
  rw [h₁]
  ring

theorem sharp (q : Scene O A X u h) (hn : ∀ x ∈ X, ¬pivot X (code u) x) :
    small X (code u) 30 ∨ small X (code u) 42 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by rw [q.size];decide)
  have hz := mul_ne_zero q.code_nz (q.nz hx)
  have hq := normalized (q.one_frequency hn) hx hz q.whole q.size
  exact (shrink hq).imp (fun e => reduce q hn (restore hz e)) (fun e => reduce q hn (restore hz e))


theorem classify (q : Scene O A X u h) :
    small X (code u) 42 ∨ small X (code u) 60 ∨
    (∃ a ∈ X, X = first (code u) a) ∨ (∃ x ∈ X, X = second (code u) x) := by
  by_cases ht : ∀ x ∈ X, ¬pivot X (code u) x
  · rcases sharp q ht with h|h
    · exact Or.inr (Or.inl (h.raise (by decide)))
    exact Or.inl h
  push Not at ht
  obtain ⟨x,hx,hp⟩ := ht
  rcases (q.three hx hp).dichotomy with h|⟨_,h⟩
  · exact Or.inr (Or.inl (q.small_three hx hp h))
  exact Or.inr (Or.inr ((q.shape hx hp h).imp_right (fun e => ⟨x,hx,e⟩)))

end Seven
end Triple

end Trace

end Directions
