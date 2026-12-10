import Submission.Tangent.Resolution

/-! Semantics of the finite five-colour list obstruction. -/
namespace HN508.Tangent
abbrev Coord := ℤ × ℤ × ℤ × ℤ

def subCo (x y : Coord) : Coord := (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
def negCo (x : Coord) : Coord := (-x.1,-x.2.1,-x.2.2.1,-x.2.2.2)
def unitCo (x : Coord) : Bool := decide (x.1^2+33*x.2.1^2+3*x.2.2.1^2+11*x.2.2.2^2=144 ∧ x.1*x.2.1+x.2.2.1*x.2.2.2=0)

inductive Rule where
 | sz (i c : ℕ)
 | adj (i j c : ℕ)
 | color (w : ℕ)
 | diff (w z c : ℕ)
 | ban (i w c : ℕ)
 | sym (i c : ℕ)
 deriving Inhabited

def cvar (i c : ℕ) := i*5+c
def svar (M i c : ℕ) := (M+i)*5+c

def origOK (N M : ℕ) (T W : ℕ → Coord) : Rule → Bool
 | .sz i c => i<N && c<5
 | .adj i j c => i<N && j<N && c<5 && unitCo (subCo (T i) (T j))
 | .color w => w<M
 | .diff w z c => w<M && z<M && c<5 && unitCo (subCo (W w) (W z))
 | .ban i w c => i<N && w<M && c<5 && unitCo (subCo (W w) (T i)) && subCo (W w) (T i) != T i && subCo (W w) (T i) != negCo (T i)
 | .sym i c => (i == 0 && (c==0 || c==1)) || (i==1 && (c==2 || c==3))

def mask : List ℕ → ℕ
 | [] => 0
 | n::ns => 2^n ||| mask ns

def lits (M : ℕ) : Rule → List ℕ × List ℕ
 | .sz i c => (((List.range 5).filter (· != c)).map (svar M i), [])
 | .adj i j c => ([],[svar M i c,svar M j c])
 | .color w => ((List.range 5).map (cvar w),[])
 | .diff w z c => ([],[cvar w c,cvar z c])
 | .ban i w c => ([],[svar M i c,cvar w c])
 | .sym i c => ([svar M i c],[])

def slot (M : ℕ) (r : Rule) : Clause := (mask (lits M r).1,mask (lits M r).2)

lemma testBit_of_mem {i : ℕ} {s : List ℕ} (hs : i ∈ s) : (mask s).testBit i = true := by
 induction s with
 | nil => simp at hs
 | cons n ns ih =>
   rcases List.mem_cons.mp hs with rfl | ht
   · simp [mask]
   · simp [mask, ih ht]

structure Model (N M : ℕ) (T W : ℕ → Coord) where
 col : ℕ → Fin 5
 pal : ℕ → ℕ → Prop
 size : ∀ i<N, ∀ c<5, ∃ b<5, b ≠ c ∧ pal i b
 adj : ∀ i<N, ∀ j<N, ∀ c<5, unitCo (subCo (T i) (T j)) → ¬(pal i c ∧ pal j c)
 diff : ∀ w<M, ∀ z<M, unitCo (subCo (W w) (W z)) → col w ≠ col z
 ban : ∀ i<N, ∀ w<M, unitCo (subCo (W w) (T i)) → subCo (W w) (T i) ≠ T i → subCo (W w) (T i) ≠ negCo (T i) → ¬pal i (col w).val
 sym : pal 0 0 ∧ pal 0 1 ∧ pal 1 2 ∧ pal 1 3

def Model.valuation {N M : ℕ} {T W} (A : Model N M T W) (k : ℕ) : Prop :=
 if k/5<M then (A.col (k/5)).val=k%5 else A.pal (k/5-M) (k%5)
private lemma valC {N M : ℕ} {T W} (A : Model N M T W) (w c : ℕ) (hw : w<M) (hc : c<5) :
 A.valuation (cvar w c) ↔ (A.col w).val=c := by
 have hv : cvar w c/5 = w := by unfold cvar; omega
 have hr : cvar w c%5 = c := by unfold cvar; omega
 simp [Model.valuation,hv,hr,hw]
private lemma valS {N M : ℕ} {T W} (A : Model N M T W) (i c : ℕ) (hc : c<5) :
 A.valuation (svar M i c) ↔ A.pal i c := by
 have hv : svar M i c/5=M+i := by unfold svar; omega
 have hr : svar M i c%5=c := by unfold svar; omega
 simp [Model.valuation,hv,hr]
private lemma satpos {N M : ℕ} {T W} (A : Model N M T W) {r : Rule} {l : ℕ}
    (hm : l∈(lits M r).1) (hv : A.valuation l) : Sat A.valuation (slot M r) := ⟨l, Or.inl ⟨testBit_of_mem hm,hv⟩⟩
private lemma satneg {N M : ℕ} {T W} (A : Model N M T W) {r : Rule} {l : ℕ}
    (hm : l∈(lits M r).2) (hv : ¬A.valuation l) : Sat A.valuation (slot M r) := ⟨l, Or.inr ⟨testBit_of_mem hm,hv⟩⟩

theorem Model.sat_rule {N M : ℕ} {T W} (A : Model N M T W) (r : Rule) (ho : origOK N M T W r) : Sat A.valuation (slot M r) := by
 classical
 cases r with
 | sz i c =>
   simp [origOK] at ho
   obtain ⟨b,hb,hne,hp⟩ := A.size i ho.1 c ho.2
   exact satpos A (l := svar M i b) (List.mem_map.mpr ⟨b,by simp [hb,hne],rfl⟩) ((valS A _ _ hb).mpr hp)
 | color w =>
   simp [origOK] at ho
   let b := (A.col w).val
   have hb : b<5 := (A.col w).isLt
   exact satpos A (l := cvar w b) (List.mem_map.mpr ⟨b,by simp [hb],rfl⟩) ((valC A _ _ ho hb).mpr rfl)
 | adj i j c =>
   simp [origOK] at ho
   rcases ho with ⟨⟨⟨hi,hj⟩,hc⟩,he⟩
   by_cases hp : A.pal i c
   · exact satneg A (l := svar M j c) (by simp [lits]) (fun h => A.adj i hi j hj c hc he ⟨hp,(valS A _ _ hc).mp h⟩)
   · exact satneg A (l := svar M i c) (by simp [lits]) (hp ∘ (valS A _ _ hc).mp)
 | diff w z c =>
   simp [origOK] at ho
   rcases ho with ⟨⟨⟨hw,hz⟩,hc⟩,he⟩
   by_cases hp : (A.col w).val = c
   · exact satneg A (l := cvar z c) (by simp [lits]) (fun h => A.diff w hw z hz he (Fin.ext (hp.trans ((valC A _ _ hz hc).mp h).symm)))
   · exact satneg A (l := cvar w c) (by simp [lits]) (hp ∘ (valC A _ _ hw hc).mp)
 | ban i w c =>
   simp [origOK] at ho
   rcases ho with ⟨⟨⟨⟨⟨hi,hw⟩,hc⟩,he⟩,h1⟩,h2⟩
   by_cases hp : (A.col w).val = c
   · exact satneg A (l := svar M i c) (by simp [lits]) (fun h => A.ban i hi w hw he h1 h2 (hp.symm ▸ (valS A _ _ hc).mp h))
   · exact satneg A (l := cvar w c) (by simp [lits]) (hp ∘ (valC A _ _ hw hc).mp)
 | sym i c =>
   simp [origOK] at ho
   have hp : A.pal i c := by
     rcases ho with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
     · exact A.sym.1
     · exact A.sym.2.1
     · exact A.sym.2.2.1
     · exact A.sym.2.2.2
   have hc : c<5 := by omega
   exact satpos A (l := svar M i c) (by simp [lits]) ((valS A _ _ hc).mpr hp)
end HN508.Tangent
