import Submission.PolyHost
import Submission.Pattern

/-! # Layout of a rooted power inside an incidence graph -/

namespace Erdos571.PolyHost
open SimpleGraph Function Fintype Pattern Finset Asymptotics Filter

abbrev Words (a b : ℕ) (F : Type*) :=
  (Fin b → F) ⊕ (Fin (b-a) → F) × (Fin a → F)

def word {a b : ℕ} {F : Type*} (hab : a ≤ b) : Words a b F → Fin b → F
  | .inl v => v
  | .inr (h,t) => fun j ↦ Fin.append h t (j.cast (Nat.sub_add_cancel hab).symm)

theorem word_embed {a b : ℕ} {F : Type*} (hab : a ≤ b) :
    Injective (fun v : Words a b F ↦ (v.isLeft, word hab v)) := by
  rintro (x|⟨x,t⟩) (y|⟨y,s⟩) h <;> simp [word, funext_iff] at h ⊢
  · exact h
  · exact ⟨fun j ↦ by simpa using h (Fin.cast (Nat.sub_add_cancel hab) (Fin.castAdd a j)),
    fun j ↦ by simpa using h (Fin.cast (Nat.sub_add_cancel hab) (Fin.natAdd (b-a) j))⟩

theorem split_edge {V L H T : Type*} (G : SimpleGraph V) (f : L → H → T)
    (c : G.Copy (incidence f)) {u v : V} (h : G.Adj u v) :
    ∃ p q l r, s(p,q) = s(u,v) ∧ c p = .inl l ∧ c q = .inr (r,f l r) := by
  have hh : (incidence f).Adj (c u) (c v) := c.toHom.map_adj h
  cases hu : c u with
  | inl x =>
    rw [hu] at hh
    cases hv : c v with
    | inl y => rw [hv] at hh; contradiction
    | inr y => rw [hv] at hh; exact ⟨u,v,x,y.1,rfl,hu, by rw [hv,(incidence_adj_left_right f x y).mp hh]⟩
  | inr y =>
    rw [hu] at hh
    cases hv : c v with
    | inl x => rw [hv] at hh; exact ⟨v,u,x,y.1,Sym2.eq_swap,hv, by rw [hu, (incidence_adj_left_right f x y).mp hh.symm]⟩
    | inr x => rw [hv] at hh; contradiction

def inputGraph {a b E : ℕ} {K F : Type*} [Fintype K] [CommSemiring F] (h : K → F)
    (c : Fin a → K → Fin E → F) : SimpleGraph (Words a b F) :=
  incidence (fun l r ↦ sample h c (Fin.append l r))

abbrev Params (r a b k : ℕ) := Site r a (Fin k) × Fin b

def copyParams {r a b k : ℕ} {F : Type*} (hab : a ≤ b) (C : Site r a (Fin k) → Words a b F) :
    Params r a b k → F := fun (v, i) ↦ word hab (C v) i

theorem copy_to_layout {r a b k : ℕ} (P : Pattern r a b) (hab : a ≤ b)
    {K F : Type*} [Fintype K] [CommSemiring F] (h : K → F) (c : Fin a → K → Fin (k*b) → F)
    (C : (P.power (Fin k)).Copy (inputGraph (b := b) h c)) :
    let z := copyParams hab C
    ∃ (ui : Fin (k*b) → Fin (b+(b-a)) → Params r a b k)
      (wi : Fin a → Fin (k*b) → Params r a b k),
      Injective (fun e j ↦ z (ui e j)) ∧ ∀ i e, sample h c (z ∘ ui e) i = z (wi i e) := by
  classical
  intro z
  let elem := (finProdFinEquiv.symm : Fin (k*b) ≃ Fin k × Fin b)
  have side (e : Fin (k*b)) := split_edge _ _ C (P.branch_adj (elem e).1 (elem e).2)
  choose p q l rhs he hp hq using side
  change ∀ e, C (p e) = .inl (l e) at hp
  change ∀ e, C (q e) = .inr (rhs e, sample h c (Fin.append (l e) (rhs e))) at hq
  let ui (e : Fin (k*b)) := Fin.append (fun d ↦ (p e, d))
    (fun d : Fin (b-a) ↦ (q e, Fin.cast (Nat.sub_add_cancel hab) (d.castAdd a)))
  let wi (i : Fin a) (e : Fin (k*b)) := (q e, Fin.cast (Nat.sub_add_cancel hab) (Fin.natAdd (b-a) i))
  refine ⟨ui, wi, ?_, ?_⟩
  all_goals
    have hinput (e : Fin (k*b)) : z ∘ ui e = Fin.append (l e) (rhs e) := by
      funext j
      refine Fin.addCases (fun d ↦ ?_) (fun d ↦ ?_) j
      · simp only [ui,Function.comp_apply,Fin.append_left]
        change word hab (C (p e)) d = _
        rw [hp e]; rfl
      · simp only [ui,Function.comp_apply,Fin.append_right]
        change word hab (C (q e)) _ = _
        rw [hq e]; simp [word]
  · intro e e' hzz
    change z ∘ ui e = z ∘ ui e' at hzz
    rw [hinput, hinput] at hzz
    have hleft : l e = l e' := funext (fun d ↦ by simpa using congrFun hzz (d.castAdd (b-a)))
    have hright : rhs e = rhs e' := funext (fun d ↦ by simpa using congrFun hzz (Fin.natAdd b d))
    have hv₁ : p e = p e' := C.injective <| by change C (p e) = C (p e'); rw [hp e,hp e',hleft]
    have hv₂ : q e = q e' := C.injective <| by change C (q e) = C (q e'); rw [hq e,hq e',hleft,hright]
    exact elem.injective <| P.edges_injective _ (by dsimp only [edges]; rw [← he,← he,hv₁,hv₂])
  · intro i e
    rw [hinput]; change _ = word hab (C (q e)) _
    rw [hq e]; simp [word]

theorem exists_subsequence_words {t a b : ℕ} {F : Type*} (hab : a ≤ b)
    (v : Fin (2*t) ↪ Words a b F) :
    ∃ ι : Fin t ↪ Fin (2*t), Injective (fun i ↦ word hab (v (ι i))) := by
  classical
  let f (i : Fin (2*t)) := word hab (v i)
  let S := univ.image f
  let lift (i : Fin (2*t)) : S := ⟨f i, mem_image_of_mem _ (mem_univ _)⟩
  let g (i : Fin (2*t)) := ((v i).isLeft, lift i)
  have hg : Injective g := by
    intro i j hij
    apply v.injective
    apply word_embed hab
    have ht : (v i).isLeft = (v j).isLeft := congrArg Prod.fst hij
    have hw : word hab (v i) = word hab (v j) := congrArg (fun z : Bool × S ↦ z.2.val) hij
    exact Prod.ext ht hw
  have hsize : t ≤ Fintype.card S := by
    have h := Fintype.card_le_of_injective g hg
    simp only [card_prod,card_bool,Fintype.card_fin] at h; omega
  let ι : Fin t ↪ S := (Fin.castLEEmb hsize).trans (Fintype.equivFin _).symm.toEmbedding
  have him (i : Fin t) : ∃ j : Fin (2*t), f j = (ι i).val := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (ι i).2
    exact ⟨j,hj⟩
  choose pick hp using him
  have hfpi : Injective (fun i ↦ f (pick i)) := by
    intro i j hij
    apply ι.injective
    exact Subtype.ext <| by simpa only [hp] using hij
  exact ⟨⟨pick, fun _ _ h ↦ hfpi (congrArg f h)⟩, hfpi⟩

theorem free_of_no_layout {r a b k T : ℕ} (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b)
    {K F : Type*} [Fintype K] [CommSemiring F] (h : K → F) (c : Fin a → K → Fin (k*b) → F)
    (hf : ∀ v : Fin T → Fin b → F, Injective v → ∃ emb : Fin k ↪ Fin T, ∃ j : Fin k → Fin b,
      ∀ (z : Params r a b k → F) (ui : Fin (k*b) → Fin (b+(b-a)) → Params r a b k)
        (wi : Fin a → Fin (k*b) → Params r a b k) (zi : Fin k → Params r a b k),
        Injective (fun e d ↦ z (ui e d)) →
        (∀ i e, sample h c (z ∘ ui e) i = z (wi i e)) → (∀ i, z (zi i) = v (emb i) (j i)) → False) :
    (P.power (Fin (2*T))).Free (inputGraph (b := b) h c) := by
  classical
  rintro ⟨C⟩
  let av : Fin a := ⟨0,ha⟩
  let cand : Fin (2*T) ↪ Words a b F :=
    ⟨fun i ↦ C (.inr (i,av)), fun {i j} hij ↦ congrArg Prod.fst (Sum.inr.inj (C.injective hij))⟩
  obtain ⟨ι, hι⟩ := exists_subsequence_words hab cand
  obtain ⟨emb,j,hj⟩ := hf _ hι
  let small := C.comp (P.includeCopy (emb.trans ι))
  obtain ⟨ui,wi,hu,hw⟩ := copy_to_layout P hab h c small
  let zi : Fin k → Params r a b k := fun i ↦ (.inr (i,av),j i)
  exact hj (copyParams hab small) ui wi zi hu hw (fun i ↦ rfl)

theorem power_lower_of_no_layout {r a b : ℕ} (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b)
    (hiso : ∀ v, ∃ e, P.src e = v ∨ P.dst e = v) {k T p N : ℕ} [Fact p.Prime] (hT : 0 < T)
    (hf : ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Fintype F], N < Fintype.card F →
      ∃ c : Fin a → ZMod p → Fin (k*b) → F,
        ∀ v : Fin T → Fin b → F, Injective v → ∃ emb : Fin k ↪ Fin T, ∃ j : Fin k → Fin b,
          ∀ (z : Params r a b k → F) (ui : Fin (k*b) → Fin (b+(b-a)) → Params r a b k)
            (wi : Fin a → Fin (k*b) → Params r a b k) (zi : Fin k → Params r a b k),
            Injective (fun e d ↦ z (ui e d)) →
            (∀ i e, sample (algebraMap (ZMod p) F) c (z ∘ ui e) i = z (wi i e)) →
            (∀ i, z (zi i) = v (emb i) (j i)) → False) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a:ℝ)/b)) =O[atTop]
      (fun n ↦ (extremalNumber n (P.power (Fin (2*T))) : ℝ)) := by
  classical
  have : Nonempty (Fin (2*T)) := Fin.pos_iff_nonempty.mp (by omega)
  apply power_isBigO_of_incidence (P.power_no_isolates hiso _) (p := p) (ha.trans_le hab) hab (k₀ := N+1)
  intro m hm
  let : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : N < Fintype.card (GaloisField p m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m (by omega)]
    exact (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨c,hc⟩ := hf _ hcard
  exact ⟨_, free_of_no_layout P ha hab (algebraMap (ZMod p) _) c hc⟩

end Erdos571.PolyHost
