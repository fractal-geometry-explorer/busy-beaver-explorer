import json, re, html, math
REPO='/home/user/busy-beaver-explorer'
GH='https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/'
src=open(REPO+'/pages/holdouts/index.html').read()
m=re.search(r'(<script id="data" type="application/json">)(.*?)(</script>)',src,re.S)
rows=json.loads(m.group(2))
B=json.load(open('bounds.json'))
maps={}
for l in open('maps.tsv'):
    M,n,v,s,h,f=l.rstrip('\n').split('\t'); maps[M]={'t':'iff','n':int(n),'v':v,'s':s,'h':h,'f':GH+f'holdouts/{M}/lean/{f}','fn':f}
for l in open('cond.tsv'):
    M,v,h,f=l.rstrip('\n').split('\t')
    maps[M]={'t':'cond','n':None,'v':v,'s':'','h':h,'f':GH+f'holdouts/{M}/lean/{f}' if f else GH+f'holdouts/{M}/lean','fn':f or 'lean/'}
# halt-together groups
ht={}
def add(a,b,how):
    ht.setdefault(a,[]).append({'m':b,'h':how}); ht.setdefault(b,[]).append({'m':a,'h':how})
add('1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE','1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC','proved in Lean and Coq (busycoq PR #77)')
F4=['1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---','1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---','1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---','1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---']
for i in range(4):
    for j in range(i+1,4): add(F4[i],F4[j],'Lean, given one condition')
rel=json.load(open(REPO+'/holdouts/related.json'))
for x in rel['same_run']:
    if x['differing_steps']==0: add(*x['machines'],'same run observed to 10^7 steps')
byM={r['m']:r for r in rows}
DM={}
for l in list(open('deepmind.tsv'))[1:]:
    M,k,p,pr=l.rstrip('\n').split('\t'); DM[M]={'k':k,'u':'https://github.com/google-deepmind/cryptids/blob/3647718/BusyBeaver/BB6/'+p}
assert all(M in byM for M in DM), [M for M in DM if M not in byM]
for r in rows:
    M=r['m']
    mp=maps.get(M); r['mp']=mp; r['dm']=DM.get(M)
    r['mt']= 0 if not mp else (1 if mp['t']=='iff' else 2)
    r['mn']= mp['n'] if mp and mp['n'] else None
    r['ht']=[dict(h, id=byM[h['m']]['id'] if h['m'] in byM else None) for h in ht.get(M,[])]
    b=B.get(M) or {}
    lb=b.get('lean'); ab=b.get('any')
    r['bl']=round(lb[0],2) if lb else None; r['bk']=lb[1] if lb else ''
    r['ba']=round(ab[0],2) if ab else None
    r['lean']=GH+(r['f'] if r['f'].startswith('holdouts/') else r['f'])+('/lean' if r['f'].startswith('holdouts/') else '')
print(sum(1 for r in rows if r['mt']==1), sum(1 for r in rows if r['mt']==2), sum(1 for r in rows if r['ht']))
data=json.dumps(rows,ensure_ascii=False,separators=(',',':')).replace('</','<\\/')
out=src[:m.start(2)]+data+src[m.end(2):]

# ---- CSS
out=out.replace('.wrap{max-width:1100px;','.wrap{max-width:1640px;')
out=out.replace('footer{font-size:.88rem;color:var(--muted)}', '''footer{font-size:.88rem;color:var(--muted)}
td.n{min-width:44ch!important;font-size:.8rem}
td.mp{white-space:normal;min-width:26ch;max-width:36ch;font-size:.8rem}
td.mp code,td.hc code{font-family:var(--mono);font-size:.74rem}
td.hc{white-space:normal;min-width:22ch;max-width:30ch;font-size:.8rem}
td.bd{font-family:var(--mono);font-size:.78rem}
td.lk{font-size:.8rem} td.lk a{margin-right:6px}
td.tg{white-space:normal;min-width:44ch;font-size:.78rem} td.tg a{white-space:nowrap;font-family:var(--mono);font-size:.72rem}
.lvl{font-size:.7rem;padding:0 5px;border-radius:4px;border:1px solid var(--rule);color:var(--muted);margin-left:4px;white-space:nowrap}
.lvl.k{border-color:var(--s-here);color:var(--s-here)} .lvl.c{border-color:var(--s-pr);color:var(--s-pr)}
.hide-run .run{display:none}
select{padding:6px 8px;border:1px solid var(--rule);border-radius:6px;background:var(--paper);color:var(--ink);font:13px var(--body)}
.stat button{all:unset;cursor:pointer;display:grid} .stat button:hover b{text-decoration:underline}
.new{outline:2px dashed var(--s-computed);outline-offset:4px}''')

# ---- New panel after "Where the 608 stand"
panel='''
<section class="panel new">
 <h2>What Lean pins down</h2>
 <p>For some machines Lean proves more than a bounded run: the whole run is the orbit of an explicit map on a few
 numbers, and the machine halts exactly when that orbit reaches the map's halting case. Others are proved to halt
 together with another holdout, so one answer settles both. Click a number to filter the table.</p>
 <div class="stats" id="lstats"></div>
</section>
'''
out=out.replace('<section class="panel">\n <h2>Growth exponents</h2>', panel+'\n<section class="panel">\n <h2>Growth exponents</h2>',1)

# ---- Table controls + header
out=out.replace(''' <div class="controls" id="chips"></div>''',''' <div class="controls" id="chips"></div>
 <div class="controls new" id="rchips"></div>
 <div class="controls new"><label class="crumb" for="sortsel">Sort by</label>
  <select id="sortsel">
   <option value="id">bbchallenge id</option>
   <option value="close">closest to a possible halt (smallest proved no-halt bound first)</option>
   <option value="far">furthest from a halt (largest proved no-halt bound first)</option>
   <option value="vars">smallest map (fewest variables first)</option>
  </select>
  <button class="chip" id="runtog" aria-pressed="false">show run statistics</button></div>''')
out=out.replace('''<th data-k="id">id</th><th data-k="m">machine</th><th data-k="c">growth</th><th data-k="al">left exp.</th>
  <th data-k="ar">right exp.</th><th data-k="w">cells</th><th data-k="d">density</th><th data-k="so">standing</th><th data-k="tc">community class</th><th data-k="n">notes</th>''',
'''<th data-k="id">id</th><th data-k="m">machine</th><th data-k="c">growth</th><th class="run" data-k="al">left exp.</th>
  <th class="run" data-k="ar">right exp.</th><th class="run" data-k="w">cells</th><th class="run" data-k="d">density</th><th data-k="so">standing</th>
  <th data-k="mt">proved map</th><th data-k="mt">halts when</th><th data-k="bl">no halt before</th><th data-k="htn">halts together with</th><th data-k="dmk">elsewhere in Lean</th><th>links</th>
  <th data-k="tc">community class</th><th data-k="n">notes</th>''')
out=out.replace('<div class="tblwrap"><table id="tbl">','<div class="tblwrap hide-run" id="tw"><table id="tbl">')

# ---- JS
js_add=r'''
const GHL = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/";
for (const r of rows) { r.htn = r.ht.length; r.dmk = r.dm ? r.dm.k : null; }
const RF = [
  ["iff", "proved map", r => r.mt === 1, "Lean proves: halts from blank tape iff the orbit of an explicit map on a fixed list of numbers reaches its halting case"],
  ["cond", "map, with a condition", r => r.mt === 2, "a map is proved, but the iff needs an assumption Lean does not check, or only the no-halt direction is proved"],
  ["ht", "halts together with another holdout", r => r.ht.length > 0, "one halting question shared with another machine on the list"],
  ["dms", "solved in DeepMind's Lean (reported)", r => r.dm && r.dm.k !== "halts-iff map only", "google-deepmind/cryptids has a Lean proof that it halts or never halts; not compiled here"],
  ["dmm", "map only in DeepMind's Lean (reported)", r => r.dm && r.dm.k === "halts-iff map only" && r.mt !== 1, "google-deepmind/cryptids proves a halts-iff map that this repository does not have; not compiled here"],
  ["big", "Lean no-halt bound past 10^100", r => (r.bl ?? 0) >= 100, "Lean proves no halt for at least 10^100 steps from blank tape"]];
let activeR = new Set();
function rvisible(r){ for (const [k, , f] of RF) if (activeR.has(k) && !f(r)) return false; return true; }
function pow10(x){ if (x == null) return ""; if (x < 6) return Math.round(10 ** x).toLocaleString("en-US");
  const e = Math.floor(x), a = 10 ** (x - e); return (a >= 1.05 ? a.toFixed(1) + "·" : "") + "10<sup>" + e.toLocaleString("en-US") + "</sup>"; }
function rchips(){
  $("rchips").innerHTML = '<span class="crumb">Lean results</span>' + RF.map(([k, t, f, g]) => `<button class="chip" data-r="${k}" aria-pressed="${activeR.has(k)}" title="${g}">${t} (${rows.filter(f).length})</button>`).join("");
  for (const b of $("rchips").querySelectorAll("button")) b.onclick = () => { const k = b.dataset.r; activeR.has(k) ? activeR.delete(k) : activeR.add(k); render(); };
  $("lstats").innerHTML = RF.map(([k, t, f, g]) => `<div class="stat"><button data-r="${k}"><b>${rows.filter(f).length}</b><span>${t}<br><small>${g}</small></span></button></div>`).join("");
  for (const b of $("lstats").querySelectorAll("button")) b.onclick = () => { activeR = new Set([b.dataset.r]); render(); $("tbl").scrollIntoView({behavior: "smooth"}); };
}
const LV = {kernel: "kernel", native: "native_decide"};
function mapCell(r){ const p = r.mp; if (!p) return "";
  return `<code>${p.v}</code>${p.s ? " from <code>" + p.s + "</code>" : ""}<span class="lvl ${p.t === "iff" ? "k" : "c"}">${p.t === "iff" ? "iff, Lean" : "conditional"}</span>`; }
function haltCell(r){ const p = r.mp; if (!p) return ""; return p.h.replace(/\^(\d+)/g, "<sup>$1</sup>"); }
function boundCell(r){ if (r.bl == null) return ""; return pow10(r.bl) + `<span class="lvl k">${LV[r.bk] || r.bk}</span>`; }
function htCell(r){ return r.ht.map(h => `<a href="${h.m}/explainer.html">${h.m}</a> <span class="crumb">(${h.h.replace(/\^(\d+)/g, "<sup>$1</sup>")})</span>`).join("<br>"); }
const DMW = {halts: "<b>halts</b>", nonhalting: "<b>never halts</b>", "halts-iff map only": "halts-iff map"};
function dmCell(r){ return r.dm ? `<a href="${r.dm.u}">DeepMind cryptids</a>: ${DMW[r.dm.k]} <span class="lvl c">reported, not compiled here</span>` : ""; }
function linkCell(r){ return `<a href="${r.x}">explainer</a><a href="${r.p}">ledger</a><a href="${r.lean}">Lean</a>` + (r.mp ? `<a href="${r.mp.f}">${r.mp.fn}</a>` : ""); }
$("sortsel").onchange = e => { const v = e.target.value;
  if (v === "id") { sortK = "id"; sortD = 1; } else if (v === "close") { sortK = "bl"; sortD = 1; } else if (v === "far") { sortK = "bl"; sortD = -1; } else { sortK = "mn"; sortD = 1; }
  table(); };
$("runtog").onclick = () => { const on = $("runtog").getAttribute("aria-pressed") !== "true"; $("runtog").setAttribute("aria-pressed", on); $("tw").classList.toggle("hide-run", !on); };
'''
out=out.replace('const fmt = n =>', js_add+'const fmt = n =>',1)
out=out.replace('function visible(r){\n  if (active.size','function visible(r){\n  if (!rvisible(r)) return false;\n  if (active.size',1)
old_row='''<td>${r.al ?? ""}</td><td>${r.ar ?? ""}</td><td>${fmt(r.w)}</td><td>${r.d}</td>
   <td class="st"><span class="dot" style="background:${cssv("--s-" + r.st)}"></span><a href="${r.p}">${standingText(r)}</a></td><td>${r.tc}</td>'''
assert old_row in out
out=out.replace(old_row,'''<td class="run">${r.al ?? ""}</td><td class="run">${r.ar ?? ""}</td><td class="run">${fmt(r.w)}</td><td class="run">${r.d}</td>
   <td class="st"><span class="dot" style="background:${cssv("--s-" + r.st)}"></span><a href="${r.p}">${standingText(r)}</a></td>
   <td class="mp">${mapCell(r)}</td><td class="hc">${haltCell(r)}</td><td class="bd">${boundCell(r)}</td><td class="tg">${htCell(r)}</td><td class="tg">${dmCell(r)}</td><td class="lk">${linkCell(r)}</td><td>${r.tc}</td>''')
out=out.replace('function render(){ stats(); chips();','function render(){ stats(); chips(); rchips();',1)
# search also over map text and partners
out=out.replace('+ " " + r.tc + " "','+ " " + r.tc + " " + (r.mp ? r.mp.v + " " + r.mp.h : "") + " " + r.ht.map(h => h.m).join(" ") + " "',1)
assert 'rchips();' in out and 'rvisible(r)' in out and 'r.mp.v' in out
open('after.html','w').write(out)
