"""Build an offline, script-free, cross-linked companion from the source and audit tables."""
from collections import defaultdict
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import csv, sys

ROOT=Path(__file__).resolve().parents[1]
E=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"evidence"
OUT=Path(sys.argv[2]) if len(sys.argv)>2 else ROOT/"Guide.html"
sections=[
 ("问题与结论","Problem /GP"),
 ("A　真实生成树","MSTTree MSTGraph MSTMinimum Standard"),
 ("B　瓶颈与阈值层","Base MSTPath MSTExchange MSTCount Layers MST TightMST"),
 ("C　全标签费用","Fees LayersIntegral"),
 ("D　平面支撑图与弦界","Planar ChordVertex ChordCore Chord"),
 ("E　试探网络与极值","Trial Rod Geometric GeometricInf Surgery Reduce Rename Attach Center Scheme Select Trim CutGraph CutBranches CutFees Cut Avoid Fork Star"),
 ("F　平行重绘与秩","MotionBasic MotionTrial MotionReady Rank Motion MotionBalance MotionSlope"),
 ("G　公共面与真实三角形","InteriorGraph InteriorBody Interior HullPlane HullSide HullBoundary WindStep WindPlane Wind FacesBase FacesLocal FacesVertex FacesCount FacesRank Faces HullTriangle HullReduction Hull HullPlaced"),
 ("G　有根树求和","CutTree /GP135/Geometry /GP135/Rules /GP135/Tree /GP135/Witness /GP135"),
 ("H　应用于有限超集","Network Contact Real")
]
def path(n):
    return (n[1:] if n.startswith("/") else "GP/"+n)+".lean"
def read_tsv(p):
    with (E/"tables"/p).open(encoding="utf-8", newline="") as h:
        yield from csv.DictReader(h,delimiter="\t",quoting=csv.QUOTE_NONE)
def insist(b, msg):
    if not b:
        raise RuntimeError(msg)
files=[path(n) for _,items in sections for n in items.split()]
actual=[str(p.relative_to(ROOT)) for parent in ("GP","GP135") for p in (ROOT/parent).glob("*.lean")]+["GP.lean","GP135.lean"]
insist(len(files)==len(set(files)) and set(files)==set(actual), set(files)^set(actual))
rows=list(read_tsv("axioms.tsv"))
byfile=defaultdict(list)
fk={f:"file"+str(k) for k,f in enumerate(files)}
key={}
for k,row in enumerate(rows):
    byfile[row["file"]].append(row)
    key[row["kernel_name"]]="d"+str(k)
uses=defaultdict(list)
used=defaultdict(list)
for row in read_tsv("direct.tsv"):
    a,b=row["declaration"],row["uses"]
    if a in key and b in key:
        uses[a].append(b)
        used[b].append(a)
routes={r["dependency"]:r["shortest_chain"].split(" -> ") for r in read_tsv("routes.tsv")
        if r["target"]=="GP.gilbert_pollak"}
def abbr(n):
    return n.split(".0.",1)[-1] if n.startswith("_private.") else n
def link(n):
    s=escape(abbr(n))
    return f'<a href="#{key[n]}">{s}</a>' if n in key else s
def links(ns):
    return "　".join(link(n) for n in ns) or "无"
text=[]
add=text.append
add("""<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'">
<title>一般 GP 证明索引</title>
<style>
:root{--ink:#122e3b;--teal:#00695c;--line:#cfdcd9;--mute:#4c6770}
*{box-sizing:border-box}html{scroll-padding:15px;background:#f8faf9;color:var(--ink)}
body{margin:0 auto;max-width:1490px;padding:0 3vw 15vh;font:16px/1.72 system-ui,sans-serif}
a{color:var(--teal);text-decoration-thickness:.05em;text-underline-offset:3px}
a:hover,a:focus{background:#f3df99;color:#102d25}
aside{position:fixed;width:250px;top:0;bottom:0;padding:36px 18px 36px 0;overflow:auto;background:#f8faf9;border-right:1px solid var(--line)}
aside a{display:block;margin:.18rem 0;padding:.16em .6em;font-size:14px;text-decoration:none}
main{padding:40px 0 80px 304px;min-width:0}h1{font-size:2.5rem;letter-spacing:-.04em;margin:.2em 0}
h2{font-size:1.55rem;margin-top:1.7em}h3{font-size:1.26rem;margin-top:2em}
b{font-weight:650}p{max-width:57em}code,pre,.mono{font-family:ui-monospace,"DejaVu Sans Mono",monospace}
nav{display:grid;grid-template-columns:repeat(auto-fit,minmax(208px,1fr));gap:13px;margin:28px 0}
nav div{background:white;border:1px solid var(--line);border-radius:10px;padding:12px;font-size:.9rem}
nav b{display:block;margin-bottom:.45em}
nav a{padding:0 .35em 0 0;display:inline-block}
.roots{margin:22px 0;border-left:4px solid var(--teal);padding:8px 20px;background:#e4f2ee;border-radius:0 8px 8px 0}
.roots a{font-weight:600;overflow-wrap:anywhere}
small,.hint{color:var(--mute);font-size:.86rem}
pre{background:white;overflow:auto;margin:.6rem 0 1.5rem;padding:1em;font-size:13px;line-height:1.6;tab-size:2;border:1px solid #e6ebea;border-radius:7px}
.group{border-top:2px solid var(--ink);margin-top:60px}
.unit{padding:10px 0 0}
.unit h3{margin-bottom:2px}
.unit h3 a{font-size:.75em}
.check{border:1px solid #c4dcd6;border-radius:7px;background:#ebf5f2;font-size:13px;overflow-wrap:anywhere}
.check.alt{background:#f2f1ec;border-color:#dddacf}
summary{padding:.55em .8em;cursor:pointer}
summary b{font-family:ui-monospace,monospace;font-size:14px}
details p{padding:0 12px;max-width:none}.step{font-size:.88rem;overflow-wrap:anywhere}
:target>details,:target.unit>h3{outline:3px solid #dfa844;outline-offset:2px;background:#fff2c5}
.tag{color:#274c46;display:inline-block;margin-right:.7rem;font-size:12px}
@media(max-width:900px){aside{position:static;width:auto;padding:12px 0;border-right:0;border-bottom:1px solid var(--line)}
aside a{display:inline-block}main{padding:10px 0}h1{font-size:1.94rem}pre{font-size:12px}}
@media print{aside{display:none}main{padding:0}pre{white-space:pre-wrap;overflow-wrap:anywhere}article{break-inside:avoid}}
</style></head><body>
<aside><a href="#home"><b>一般 GP 证明索引</b></a>
<a href="#directory">模块目录</a>""")
for j,(title,_) in enumerate(sections):
    add(f'<a href="#s{j}">{escape(title)}</a>')
add('<a href="#home">回到定理</a></aside><main id="home">')
add('<small>数学研究　/　Gilbert–Pollak　/　Lean 4.19.0</small><h1>一般 GP 的形式化证明</h1>')
add('<p>任意至少含两个互异点的有限平面点集 X 都满足 <b>S(X) ≥ (√3 / 2) M(X)</b>。下确界遍历包含 X 的全部有限点集。</p>')
add('<div class="roots">')
for n,descr in [("GP.gilbert_pollak","主定理"),("GP.gilbert_pollak_library","仅依赖 mathlib 的题面"),
                ("GP.gilbert_pollak_standard","无向生成树表述"),("GP.geometric_contact","一般几何接点"),
                ("GP.S_eq_geometric_inf","线段网络与下确界")]:
    add(f'<p>{descr}　{link(n)}</p>')
add('</div>')
add(f'<p>共 {len(files)} 个模块，{len(rows)} 条源码定理。用浏览器查找功能检索名称。展开定理标题即可查看传递公理、直接调用以及从主定理到它的路径。点击同页名称可跳转。</p>')
add('<p class="hint">“主链”表示出现在 GP.gilbert_pollak 的依赖闭包内。“单列”包括其它对外表述、积分对应及补充证明。直接调用只列具名源码定理，完整记录含定义和库常量，见 evidence/tables。此页离线可读，不使用脚本。</p>')
add('<h2 id="directory">模块目录</h2><nav>')
for j,(title,ns) in enumerate(sections):
    add(f'<div><b>{escape(title)}</b>')
    for n in ns.split():
        f=path(n)
        add(f'<a href="#{fk[f]}">{escape(f[:-5].split("/")[-1])}</a>')
    add('</div>')
add('</nav>')
for j,(title,ns) in enumerate(sections):
    add(f'<section id="s{j}" class="group"><h2>{escape(title)}</h2>')
    for n in ns.split():
        f=path(n)
        source=(ROOT/f).read_text()
        lines=source.splitlines(keepends=True)
        chunk=byfile[f]
        add(f'<div class="unit" id="{fk[f]}"><h3>{escape(f)}　<a href="#directory">目录 ↑</a></h3>')
        add(f'<small>{len(lines)} 行　·　{len(chunk)} 条具名定理</small>')
        def segment(a,b):
            content="".join(lines[a:b])
            if content:
                add(f'<pre><code>{escape(content)}</code></pre>')
            return content
        check=segment(0,int(chunk[0]["line"])-1 if chunk else len(lines))
        for i,r in enumerate(chunk):
            d=r["kernel_name"]
            ismain=r["in_main"]=="1"
            insist(ismain==(d in routes),d)
            role="主链" if ismain else "单列"
            vis=" · 私有" if r["visibility"]=="private" else ""
            klass="check" if ismain else "check alt"
            add(f'<article id="{key[d]}"><details class="{klass}"><summary><span class="tag">{role}{vis}　L{r["line"]}</span><b>{escape(abbr(d))}</b></summary>')
            add(f'<p>传递公理　{escape(r["axioms"]) or "无"}</p>')
            add(f'<p>直接使用　{links(uses[d])}</p><p>被直接使用于　{links(used[d])}</p>')
            if ismain:
                add('<p class="step">依赖路径　'+' → '.join(link(x) for x in routes[d])+'</p>')
            add(f'<p><a href="#{fk[f]}">文件开头</a>　<a href="#home">主定理入口</a></p></details>')
            check+=segment(int(r["line"])-1,int(chunk[i+1]["line"])-1 if i+1<len(chunk) else len(lines))
            add('</article>')
        insist(source==check,f)
        add('</div>')
    add('</section>')
add('</main></body></html>')
class Test(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.refs=set()
        self.code=[]
        self.inside=False
    def handle_starttag(self,tag,attrs):
        insist(tag not in ("iframe","script","img","object","embed"),tag)
        if tag=="code":
            self.inside=True
        for k,v in attrs:
            if k=="id":
                insist(v not in self.ids,v)
                self.ids.add(v)
            if k=="href":
                insist(v.startswith("#"),v)
                self.refs.add(v[1:])
    def handle_endtag(self,tag):
        if tag=="code":
            self.inside=False
    def handle_data(self,data):
        if self.inside:
            self.code.append(data)

out="\n".join(text)
c=Test()
c.feed(out)
c.close()
insist(c.refs<=c.ids,c.refs-c.ids)
insist("".join(c.code)=="".join((ROOT/f).read_text() for f in files),"rendered text differs")
OUT.write_text(out,encoding="utf-8")
print("Guide verified",len(files),"sources",len(rows),"theorems",len(c.ids),"anchors",len(c.refs),"distinct targets")
