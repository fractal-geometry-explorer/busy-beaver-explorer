import sys, json, re
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools.stopmacro import StopMacro
def label(Lprev, Rprev, L, R):
    s=''.join(map(str,Lprev))
    if s=='' : return 'round starts: sweep from the left end'
    if s.endswith('0'): return 'a mark is on top: a sub-round opens and sweeps'
    m=re.search(r'0(1*)01$',s)
    if m:
        k=len(m.group(1))
        what={0:'a mark',1:'two pairs',2:'a seam and a pair'}.get(k,f'{k} ones')
        return f'pop: a glider eats {what} (first block +{k}, next +3)'
    m=re.search(r'0(1+)011$',s)
    if m: return f'split: {len(m.group(1))} ones become a new first block'
    return 'other move'
def data(M, start, exclude00=False):
    sm=StopMacro(M, exclude00=exclude00)
    L,R=[],list(start); n=0; ev=[{'n':0,'L':'','R':R,'m':'start'}]
    while True:
        L2,R2,st,key=sm.step(L,R); n+=st
        ev.append({'n':n,'L':''.join(map(str,L2)),'R':R2,'m':label(L,R,L2,R2)})
        L,R=L2,R2
        if not L: break
    return ev
JS = r'''(function(){var D=%s;var i=0;var el=document.getElementById('%s');
function cells(e){var c=[];for(var j=0;j<e.L.length;j++)c.push(e.L[j]);c.push('E');e.R.forEach(function(b,k){if(k)c.push('0');for(var j=0;j<b;j++)c.push('1');});return c;}
function kind(L,j){var a=L[j-1],b=L[j],c=L[j+1];if(L[j]=='0'&&(L[j-1]=='0'||L[j+1]=='0'))return 'mark';if(L[j]=='1'&&(L[j-1]=='1'||L[j+1]=='1'))return 'seam';return 'pair';}
function draw(){var e=D[i];var c=cells(e);var W=Math.max.apply(null,D.map(function(x){return cells(x).length;}));var s=Math.max(2,Math.min(6,Math.floor(640/W)));
var h='<svg viewBox="0 0 '+(W*s+2)+' 26" style="width:100%%;height:auto;max-width:'+(W*s+2)+'px">';
for(var j=0;j<c.length;j++){var x=c[j],col;if(x=='E')col='var(--head)';else if(j<e.L.length){var k=kind(e.L,j);col=x=='1'?(k=='seam'?'#3b82f6':'var(--fg2)'):(k=='mark'?'#ef4444':'var(--line)');}else col=x=='1'?'var(--accent)':'var(--line)';
h+='<rect x="'+(1+j*s)+'" y="'+(x=='E'?2:6)+'" width="'+(s-(s>2?1:0))+'" height="'+(x=='E'?22:14)+'" fill="'+col+'"/>';}
h+='</svg>';var sep=(e.L.match(/00|11/g)||[]).length;
el.querySelector('.pic').innerHTML=h;
el.querySelector('.txt').innerHTML='stop point '+i+' of '+(D.length-1)+', step '+e.n+': <b>'+e.m+'</b><br>blocks ['+e.R.join(', ')+']; left part '+e.L.length+' cells, '+sep+' marks/seams on the stack';}
el.querySelector('.prev').onclick=function(){if(i>0)i--;draw();};el.querySelector('.next').onclick=function(){if(i<D.length-1)i++;draw();};
el.querySelector('.first').onclick=function(){i=0;draw();};el.querySelector('.last').onclick=function(){i=D.length-1;draw();};draw();})();'''
def widget(M, start, wid, exclude00=False):
    ev=data(M,start,exclude00)
    html=(f'<div id="{wid}" style="border:1px solid var(--line);padding:10px;border-radius:6px">'
          '<div class="pic"></div><div class="txt" style="font:13px var(--mono);margin:6px 0"></div>'
          '<button class="first">&#124;&lt;</button> <button class="prev">&lt; prev</button> '
          '<button class="next">next &gt;</button> <button class="last">&gt;&#124;</button></div>')
    return ev, html, '<script>'+JS%(json.dumps(ev,separators=(',',':')),wid)+'</script>'
if __name__=='__main__':
    ev,h,s=widget(sys.argv[1],list(map(int,sys.argv[2:])),'g13stack')
    print(len(ev), len(s))
