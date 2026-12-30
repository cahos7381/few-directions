module

public import Addenda.Asymptotics.Anti28Slope

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Directions.Anti.Frame Wiring

variable {P : Finset ℂ} {r : ℕ} {F : V → ℝ}

/-- A conic contains all but at most r−1 points of P. -/
def Near (P : Finset ℂ) (r : ℕ) : Prop :=
  ∃ Q ⊆ P, OnConic Q ∧ P.card < Q.card + r

theorem on_conic_iff :
    OnConic P ↔ ∃ F, Form 2 F ∧ (∃ Y, F Y ≠ 0) ∧ ∀ z∈P, F (vertex z)=0 := by
  constructor
  · rintro ⟨a,b,c,d,e,f,hn,hz⟩
    let F := fun X : V => a*(X 1*X 1) + b*(X 1*X 2) + c*(X 2*X 2) +
      d*(X 0*X 1) + e*(X 0*X 2) + f*(X 0*X 0)
    have h (i j : Fin 3) (t : ℝ) : Form 2 (fun X => t*(X i*X j)) :=
      ((Form.coord i).mul (Form.coord j)).smul _
    refine ⟨F,(((((h 1 1 a).add (h 1 2 b)).add (h 2 2 c)).add (h 0 1 d)).add
      (h 0 2 e)).add (h 0 0 f),?_,?_⟩
    · by_contra! hv
      have ha : a=0 := by simpa [F,e₁] using hv e₁
      have hc : c=0 := by simpa [F,e₂] using hv e₂
      have hf : f=0 := by simpa [F,e₀] using hv e₀
      have hb : b=0 := by simpa [F,e₁,e₂,ha,hc] using hv (e₁+e₂)
      have hd : d=0 := by simpa [F,e₀,e₁,ha,hf] using hv (e₀+e₁)
      have he : e=0 := by simpa [F,e₀,e₂,hc,hf] using hv (e₀+e₂)
      simp [ha,hb,hc,hd,he,hf] at hn
    intro z hm
    simpa [F,vertex,pow_two,mul_assoc] using hz _ hm
  rintro ⟨F,hF,⟨Y,hn⟩,hz⟩
  refine ⟨F e₁,F (e₁+e₂)-F e₁-F e₂,F e₂,F (e₀+e₁)-F e₀-F e₁,
    F (e₀+e₂)-F e₀-F e₂,F e₀,?_,?_⟩
  · by_contra! hv
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hv
    simp [ha,hc,hf] at hb hd he
    exact hn (by rw [quadratic hF rfl];simp [quad,ha,hb,hc,hd,he,hf])
  intro z hm
  have h := hz z hm
  rw [quadratic hF rfl] at h
  simp [quad,vertex] at h
  linarith

theorem samples_card (P : Finset ℂ) (F : V → ℝ) :
    (univ.filter (fun i : ↥P => F (vertices P i) ≠ 0)).card +
      (P.filter (fun z => F (vertex z)=0)).card = P.card := by
  change (P.attach.filter fun i => F (vertex i.val) ≠ 0).card + _ = _
  rw [filter_attach (fun z => F (vertex z) ≠ 0),card_map,card_attach,add_comm]
  exact card_filter_add_card_filter_not (fun z => F (vertex z)=0)

theorem near_iff : Near P r ↔ NearConic (vertices P) r := by
  constructor
  · rintro ⟨Q,hQ,hc,hs⟩
    obtain ⟨F,hF,hn,hz⟩ := on_conic_iff.mp hc
    have hsub : Q ⊆ P.filter (fun z => F (vertex z)=0) :=
      fun z hz' => mem_filter.mpr ⟨hQ hz',hz _ hz'⟩
    have hm := card_le_card hsub
    have hh := samples_card P F
    exact ⟨F,hF,hn,by omega⟩
  rintro ⟨F,hF,hn,hs⟩
  have hh := samples_card P F
  exact ⟨_,filter_subset (fun z => F (vertex z)=0) P,
    on_conic_iff.mpr ⟨F,hF,hn,fun z hz => (mem_filter.mp hz).2⟩,by omega⟩

/-- The affine form of the criterion: a low-degree solution of the
opposite-value equations at crossings is equivalent to near-conicity. -/
theorem slope_iff (hp : Regular P) (hr : 1≤r) (hs : (r+1)*(3*r-1)<P.card) :
    Opposite P r ↔ ∃ Q ⊆ P, OnConic Q ∧ P.card < Q.card + r := by
  change Opposite P r ↔ Near P r
  rw [opposite_iff_rows hp hr,near_iff,criterion (no_three hp.gen) hr (by simpa using hs)]

/-- The concrete system of missing-slope polynomials is always admissible
in degree m+1−n. -/
theorem jet_opposite (hp : Regular P) (hne : P.Nonempty) :
    Opposite P (Jet.deficit P) := by
  obtain ⟨z,hz⟩ := hne
  refine ⟨Jet.weight P,fun _ hx => (Jet.weight_degree hp hx).le,⟨z,hz,?_⟩,?_⟩
  · intro hn
    have h := Jet.fundamental hp hz
    rw [hn,zero_mul] at h
    exact Jet.packet_ne _ h.symm
  exact fun _ hx _ hy hne => Jet.opposite hp hx hy hne rfl

theorem jet_near (hp : Regular P) (hr : 1≤Jet.deficit P)
    (hs : (Jet.deficit P+1)*(3*Jet.deficit P-1)<P.card) :
    ∃ Q ⊆ P, OnConic Q ∧ P.card < Q.card + Jet.deficit P :=
  (slope_iff hp hr hs).mp (jet_opposite hp (card_pos.mp (by omega)))

end Directions.Anti
