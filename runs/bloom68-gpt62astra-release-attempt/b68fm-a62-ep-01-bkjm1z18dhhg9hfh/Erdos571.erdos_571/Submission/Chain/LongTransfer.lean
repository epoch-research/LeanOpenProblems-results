import Submission.Chain.LongMenu

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The one-ended transfer interface. `Q` can cover *all input rows* while
`w` pays only for the rows retained after finding a common seed. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

def SocketMenu (H J : Host) (col : Bool) (L b R V w : ℕ) : Prop :=
  ∀ p (y : Fin R → ℕ) (Q : Finset ℕ), Q.card≤R*V →
    (∀ r, J.Adj (y r) p ∧ H.side (y r)=col) →
    ∃ r : Fin b ↪ Fin R, ∃ z ∉ Q, ∀ i (U : Finset ℕ), U.card+L+2≤w → Reach H L (y (r i)) z U

/-- Choose the input row quota from the arc density and pool size *before*
 the degree scale diverges. The excluded old labels cost one power of `d`
 because the chosen shared tip is at a nonzero position of the suffix. -/
theorem finite_menu {H J j s L o w K d c b V} (hs : s≤1) (hj : s+3≤j) (hL : j+s≤L)
    (sub : J.Sub H) (hD : ∀ x, (H.nb x).card≤K*d) (hd : 0<d) {T} (hT : Robust H j o w T)
    (heavy : ∀ e∈J.edges, d^(j-1) ≤ c*(fiber T (arc s o) e).card) :
    let a := j-(s+1); let C := c*K^s; let R := 2*C*K^a*b+1
    2*C*(R*V)*K^(a-1) ≤ d → SocketMenu H J (phase s o) L b R V w := by
  intro a C R hscale p y Q hQ good
  let τ := (L-j-s)%2; let u := j-τ-(s+1)
  have ht : τ≤1 := by dsimp [τ]; omega
  have hu : 0<u ∧ u≤a := by dsimp [u,a]; omega
  have eu : s+1+u=j-τ := by dsimp [u]; omega
  have ha : a+s=j-1 := by dsimp [a]; omega
  let P := pool H a (phase (s+1) o) p
  let S (i : Fin R) := fiber T (arc s o) (directed (phase s o) (y i) p)
  let F (i : Fin R) := (S i).image (window (s+1) a)
  let A (i : Fin R) := (F i).filter fun g ↦ g u ∉ Q
  have subP (i) : F i ⊆ P := by
    intro v hv; obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    have eq := directed_inj (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨window_row (row_fits (hT.rows (mem_filter.mp hf).1)) (by dsimp [a];omega),by simp [eq.2]⟩
  have bad := pool_bad (p:=p) (o:=phase (s+1) o) hu hD Q
  have mass (i) : d^a ≤ C*(F i).card := by
    have hm := heavy _ (stored (good i).1 (sub.2.1 ▸ (good i).2))
    change d^(j-1) ≤ c*(S i).card at hm
    have hs' := seed_bound (x:=y i) (p:=p) (by omega : s<j) hD hT.rows
    change (S i).card ≤ (F i).card*(K*d)^s at hs'
    apply Nat.le_of_mul_le_mul_right (c:=d^s) _ (pow_pos hd _)
    calc d^a*d^s = d^(j-1) := by rw [← pow_add,ha]
         _ ≤ c*((F i).card*(K*d)^s) := hm.trans (Nat.mul_le_mul_left _ hs')
         _ = _ := by dsimp only [C]; rw [mul_pow]; ring
  have mass' (i) : d^a ≤ 2*C*(A i).card := by
    let B := P.filter fun g ↦ g u∈Q
    have hb : (F i).card ≤ (A i).card+B.card := by
      apply (card_le_card (t:=A i ∪ B) ?_).trans (card_union_le ..)
      intro g hg; by_cases eq : g u∈Q
      · exact mem_union_right _ (mem_filter.mpr ⟨subP i hg,eq⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hg,eq⟩)
    have small : 2*C*B.card ≤ d^a := by
      calc _ ≤ 2*C*(Q.card*(K*d)^(a-1)) := Nat.mul_le_mul_left _ bad
           _ ≤ 2*C*((R*V)*(K*d)^(a-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ)
           _ = (2*C*(R*V)*K^(a-1))*d^(a-1) := by rw [mul_pow]; ring
           _ ≤ d*d^(a-1) := Nat.mul_le_mul_right _ hscale
           _ = d^a := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    nlinarith only [mass i,small,Nat.mul_le_mul_left C hb]
  obtain ⟨v,_,r,hv⟩ := common_seed (D:=d^a) (b:=b) (pow_pos hd _) (Nat.lt_succ_self _) P A
    (by simpa only [mul_pow] using pool_bound (a:=a) (o:=phase (s+1) o) (p:=p) hD)
    (fun i ↦ (filter_subset ..).trans (subP i)) mass'
  -- If `b=0` no path is requested, but the shared label must still be fresh.
  by_cases hb : b=0
  · subst b; exact ⟨r,Q.sup id + 1,fun h ↦ (Nat.not_succ_le_self _) (le_sup (f:=id) h),fun i ↦ i.elim0⟩
  obtain ⟨i₀⟩ : Nonempty (Fin b) := ⟨⟨0,Nat.pos_of_ne_zero hb⟩⟩
  refine ⟨r,v u,(mem_filter.mp (hv i₀)).2,?_⟩
  intro i U hU
  obtain ⟨f,hf,eq⟩ := mem_image.mp (mem_filter.mp (hv i)).1
  have ey := (directed_inj (mem_filter.mp hf).2).1
  have ez : f (j-τ)=v u := by simpa only [window_at _ hu.2,eu] using congrFun eq u
  rw [← ey,← ez]; exact realize hT (by omega) hs hL (mem_filter.mp hf).1 hU

def endpointSide (j : ℕ) (op rev : Bool) := if rev then phase j op else op

/-- Fix the chain orientation to `op`. Even at nonzero `l`, when `j=k` is
even *every* site has endpoint color. Odd opposite-color paths are reversed. -/
theorem site_mode {j k L} (hj : 3≤j) (hk : j≤k) (hL : k≤L) (i : ℕ) (op : Bool) :
    ∃ (rev : Bool) (s : ℕ), s≤1 ∧ s+3≤j ∧ j+s≤L ∧
      phase s (endpointSide j op rev)=xor (chainSide k (site i)) op := by
  by_cases h : xor (chainSide k (site i)) op = op
  · exact ⟨false,0,by omega,by omega,by omega,by simpa [endpointSide] using h.symm⟩
  have flip : xor (chainSide k (site i)) op = !op := Bool.eq_not_of_ne h
  by_cases odd : j%2=1
  · exact ⟨true,0,by omega,by omega,by omega,by rw [flip]; simp [endpointSide,phase,bit,odd]⟩
  have hne : j≠k := by
    intro eq; subst k; have he : j%2=0 := by omega
    simp [chainSide_site,Nat.mul_mod,he] at h
  exact ⟨false,1,by omega,by omega,by omega,by rw [flip]; simp [endpointSide,phase,bit]⟩

/-- Indexwise choice with a harmless default off a large set. -/
theorem ev_choose {W : World} {α : Type*} (fallback : ℕ → α) {P : ℕ → α → Prop}
    (h : ∀ᶠ i in W.u.toFilter, ∃ v, P i v) : ∃ f : ℕ → α, ∀ᶠ i in W.u.toFilter, P i (f i) := by
  let f i := if h : ∃ v, P i v then h.choose else fallback i
  exact ⟨f,h.mono fun i hi ↦ by simpa [f,hi] using hi.choose_spec⟩

/-- Extract the menu refinement first, then quantify over guide powers in it.
The row count depends on the refinement's density coefficient, not on `d`. -/
theorem menu_refinement {W : World} {G j k op} (hj : 3≤j) (hk : j≤k) (hb : W.Bounded G)
    (hs : AllSmall W G (j-1)) (hp : Persistent W G (pathForm j) op)
    (H : Seq) (href : W.Ref H G) (siteIdx L b V w : ℕ) (hL : k≤L) :
    ∃ (R : ℕ) (J : Seq), W.Ref J H ∧ ∀ᶠ i in W.u.toFilter,
      SocketMenu (H i) (J i) (xor (chainSide k (site siteIdx)) op) L b R V w := by
  have hb' := bounded_sub hb href
  obtain ⟨C,hc⟩ := robust_mass hj hb' (fun t h₁ h₂ u ↦ negl_sub href (hs t h₁ h₂ u)) (hp H href)
  obtain ⟨rev,s,hs1,hsj,hsL,hcol⟩ := site_mode hj hk hL siteIdx op
  let o := endpointSide j op rev
  have cls : ∀ᶠ i in W.u.toFilter, ∃ T, Robust (H i) j o w T ∧ W.n i*W.d i^j≤C*T.card := by
    filter_upwards [hc w] with i hi; obtain ⟨T,hT,hm⟩ := hi
    cases rev
    · exact ⟨T,hT,hm⟩
    · exact ⟨_,hT.flip,by rwa [mirror_card hT]⟩
  obtain ⟨T,hT⟩ := ev_choose (fun _ ↦ ∅) cls
  let c := 2*(W.K+1)*C; let a := j-(s+1); let R := 2*(c*W.K^s)*W.K^a*b+1
  have arcs : ∀ᶠ i in W.u.toFilter, ∃ J : Host, J.Sub (H i) ∧ W.n i*W.d i ≤ c*W.K^(j-1)*J.edges.card ∧
      ∀ e∈J.edges, W.d i^(j-1) ≤ c*(fiber (T i) (arc s o) e).card := by
    filter_upwards [hT,hb',W.d_top.eventually_ge_atTop 1] with i hT hb hd
    exact dense_arcs (by omega) hd hb.1 hb.2 hT.1.rows hT.2
  obtain ⟨J,hJ⟩ := ev_choose H arcs
  refine ⟨R,J,⟨⟨_,hJ.mono fun _ hi ↦ hi.2.1⟩,hJ.mono fun _ hi ↦ hi.1⟩,?_⟩
  filter_upwards [hT,hJ,hb',W.d_top.eventually_ge_atTop 1,
    W.d_top.eventually_ge_atTop (2*(c*W.K^s)*(R*V)*W.K^(a-1))] with i hT hJ hb hd hd'
  rw [← hcol]; exact finite_menu hs1 hsj hsL hJ.1 hb.2 hd hT.1 hJ.2.2 hd'

end
end SC.Long
