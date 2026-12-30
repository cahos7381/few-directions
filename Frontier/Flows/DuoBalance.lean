/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoRows

/-!
# Densely repeated records have a fixed base or a rich skew pair
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Duo

open Complex Corners Grid Views Views.Spread Dilations Observers

variable {X Y U : Finset ℂ} {a b x y z w : ℂ} {f g : ℂ → ℂ}
  {E F : Finset (ℂ × ℂ)} {K B T c d : ℕ}

theorem Sample.balance (h : Sample E f g) (hs : E ⊆ X ×ˢ Y)
    (hp : ∀ a, (fixed E f a).card ≤ d)
    (hr : ∀ x ∈ X, ∀ z ∈ X, base f x ≠ base f z → (coincide E f g x z).card ≤ c) :
    E.card^2 ≤ (E.image (word f g)).card * (d*X.card+c*X.card^2) := by
  let A := equal E (word f g)
  let F (p : (ℂ × ℂ) × ℂ × ℂ) := base f p.1.1 = base f p.2.1
  have h₁ : (A.filter F).card ≤ d*X.card := by
    apply card_le_mul_card_image_of_maps_to (f:=fun p => p.1.1)
    · exact fun _ he => (mem_product.mp (hs (eq_mem.mp (mem_filter.mp he).1).1)).1
    intro x _
    apply le_trans _ (hp (base f x))
    apply card_le_card_of_injOn Prod.snd
    · intro p he
      obtain ⟨hh,hx⟩ := mem_filter.mp he
      obtain ⟨hh,hg⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨(eq_mem.mp hh).2.1,hg.symm.trans (congrArg (base f) hx)⟩
    rintro ⟨⟨a,b⟩,p⟩ he ⟨⟨u,v⟩,q⟩ hh heq
    change p=q at heq
    obtain ⟨he,hx⟩ := mem_filter.mp he
    obtain ⟨hh,hu⟩ := mem_filter.mp hh
    change a=x at hx
    change u=x at hu
    subst a u q
    obtain ⟨hb,_,h₁⟩ := eq_mem.mp (mem_filter.mp he).1
    obtain ⟨hv,_,h₂⟩ := eq_mem.mp (mem_filter.mp hh).1
    exact Prod.ext (Prod.ext rfl (h.unique hb hv (h₁.trans h₂.symm))) rfl
  have h₂ : (A.filter fun p => ¬F p).card ≤ c*X.card^2 := by
    rw [sq,←card_product]
    apply card_le_mul_card_image_of_maps_to (f:=fun p => (p.1.1,p.2.1))
    · intro p he
      obtain ⟨h₁,h₂,_⟩ := eq_mem.mp (mem_filter.mp he).1
      exact mem_product.mpr ⟨(mem_product.mp (hs h₁)).1,(mem_product.mp (hs h₂)).1⟩
    rintro ⟨x,z⟩ hq
    obtain ⟨hx,hz⟩ := mem_product.mp hq
    by_cases hd : base f x=base f z
    · have hh : ((A.filter fun p => ¬F p).filter fun p => (p.1.1,p.2.1)=(x,z)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hp,h⟩ := mem_filter.mp hp
        apply (mem_filter.mp hp).2
        unfold F
        rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2,hd]
      rw [hh,card_empty]
      exact Nat.zero_le _
    apply le_trans _ (hr x hx z hz hd)
    apply card_le_card_of_injOn (fun p => p.1.2)
    · rintro ⟨⟨a,b⟩,u,v⟩ he
      obtain ⟨ha₀,hq'⟩ := mem_filter.mp he
      obtain ⟨rfl,rfl⟩ : a=x ∧ u=z := Prod.mk.inj hq'
      obtain ⟨ha,hu,hb⟩ := eq_mem.mp (mem_filter.mp ha₀).1
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,ha,v,hu,hb⟩
    rintro ⟨⟨a,b⟩,u,v⟩ he ⟨⟨a',b'⟩,u',v'⟩ hh hq'
    change b=b' at hq'
    obtain ⟨ha₀,ha⟩ := mem_filter.mp he
    obtain ⟨hb₀,hb⟩ := mem_filter.mp hh
    obtain ⟨rfl,rfl⟩ : a=x ∧ u=z := Prod.mk.inj ha
    obtain ⟨rfl,rfl⟩ : a'=a ∧ u'=u := Prod.mk.inj hb
    subst b'
    obtain ⟨_,hv,h₁⟩ := eq_mem.mp (mem_filter.mp ha₀).1
    obtain ⟨_,hv',h₂⟩ := eq_mem.mp (mem_filter.mp hb₀).1
    exact Prod.ext rfl (Prod.ext rfl (h.unique hv hv' (h₁.symm.trans h₂)))
  apply (image_bound E (word f g)).trans
  apply Nat.mul_le_mul_left
  exact (card_filter_add_card_filter_not (s:=A) F).symm.le.trans (Nat.add_le_add h₁ h₂)

def price (K : ℕ) := 2*K^3*(K+K^2)+1

theorem Sample.branch (h : Sample E f g) (hs : E ⊆ X ×ˢ Y)
    (hT : 0<T) (hx : X.card ≤ K*T) (he : T^2 ≤ K*E.card)
    (hw : (E.image (word f g)).card ≤ K*T) :
    (∃ a, T^2 ≤ price K*(fixed E f a).card) ∨
      ∃ x ∈ X, ∃ z ∈ X, base f x ≠ base f z ∧ T ≤ price K*(coincide E f g x z).card := by
  by_contra! hn
  let p := price K
  have ph : 0<p := Nat.succ_pos _
  have hh := h.balance hs (d:=T^2/p) (c:=T/p)
    (fun a => (Nat.le_div_iff_mul_le ph).mpr (by rw [mul_comm];exact (hn.1 a).le))
    (fun x h₁ z h₂ hn' => (Nat.le_div_iff_mul_le ph).mpr (by rw [mul_comm]; exact (hn.2 x h₁ z h₂ hn').le))
  have h₁ : p*(T^2/p)*X.card ≤ T^2*(K*T) := Nat.mul_le_mul (Nat.mul_div_le ..) hx
  have h₂ : p*(T/p)*X.card^2 ≤ T*(K*T)^2 :=
    Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.pow_le_pow_left hx 2)
  have h₃ : p*E.card^2 ≤ K*T*(T^2*(K*T)+T*(K*T)^2) := by
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [mul_left_comm,mul_add,←mul_assoc p,←mul_assoc p]
    exact Nat.mul_le_mul hw (Nat.add_le_add h₁ h₂)
  have hg := Nat.mul_le_mul_left p (Nat.pow_le_pow_left he 2)
  unfold p price at h₃ hg
  linarith only [hg,Nat.mul_le_mul_left (K^2) h₃,
    Nat.pow_pos (n:=4) hT,Nat.zero_le (K^4*T^4),Nat.zero_le (K^5*T^4)]

end Directions.BandGap.Lift.Duo
