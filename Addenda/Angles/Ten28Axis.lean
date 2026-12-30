module

public import Addenda.Angles.Ten28Levels

/-!
# An odd reflection gives at most four ordinates
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


theorem Sample.fibres (s : Sample Y h a b c) :
    Y.card ≤ 2 * (Y.image (read a b c)).card := by
  apply Y.card_le_mul_card_image
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  apply le_trans _ (card_le_two (a := z) (b := c/a/z))
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  simp only [mem_insert,mem_singleton]
  apply slot_eq s.first (s.ne hy) (s.ne hz) (b := b)
  simpa only [read, sub_right_inj,inv_inj] using he

theorem Sample.promote (s : Sample Y h a b c) {m : ℕ} (hm : Odd m) :
    Sample Y (h*m) a b c := by
  refine ⟨s.odd.mul hm,s.first,s.last,?_,?_⟩
  · intro y hy
    rw [pow_mul,s.root y hy,one_pow]
  intro y hy
  obtain ⟨x,hx,he⟩ := s.data y hy
  exact ⟨x,by rw [pow_mul,hx,one_pow],he⟩

theorem Sample.symmetric (s : Sample Y h a b c) {m : ℕ} (hm : Odd m)
    (hr : (c/a)^m = 1) : Y.card ≤ 4 := by
  let t := s.promote hm
  obtain ⟨k,hk⟩ := hm
  let w := (c/a)^(k+1)
  have hw : w^(h*m) = 1 := by
    unfold w
    rw [←pow_mul,show (k+1)*(h*m)=m*((k+1)*h) by ring,pow_mul,hr,one_pow]
  have hc : c = a*w^2 := by
    unfold w
    rw [←pow_mul,show (k+1)*2 = m+1 by omega,pow_succ,hr,one_mul,
      mul_div_cancel₀ _ s.first]
  exact s.fibres.trans (Nat.mul_le_mul_left 2 (t.levels hw hc))

theorem Sample.repeated (s : Sample Y h a b c) (hx : x ∈ Y) (hy : y ∈ Y)
    (hne : x ≠ y) (he : read a b c x = read a b c y) : Y.card ≤ 4 := by
  have he' : slot a b c x = slot a b c y := by
    simpa only [read,sub_right_inj,inv_inj] using he
  have hg := (slot_eq s.first (s.ne hx) (s.ne hy) he').resolve_left hne
  apply s.symmetric s.odd
  rw [←(eq_div_iff (s.ne hy)).mp hg,mul_pow,s.root x hx,s.root y hy,one_mul]

end Directions.Ten28
