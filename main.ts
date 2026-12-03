const ag='SUM AVERAGE MIN MAX COUNT CONCAT'.split(' ');
import{readFileSync,readdirSync,mkdirSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const Y=v=>typeof v,bad=c=>{throw '#'+c},get=v=>{if(v&&Y(v)==='object')throw v.e;return v},ok=f=>{try{return f()}catch(e){if(Y(e)!=='string')throw e;return{e}}};
const fin=x=>Number.isFinite(x)?x:bad('NUM!');
function N(v){v=get(v);if(v===null)return 0;if(Y(v)!=='string')return +v;let m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i.exec(v);return m?+m[1]/(m[2]?100:1):bad('VALUE!')}
function T(v){v=get(v);return v===null?'':Y(v)==='boolean'?v?'TRUE':'FALSE':Y(v)==='number'?String(v===0?0:+v.toPrecision(15)):v}
function B(v){v=get(v);return Y(v)==='string'?/^true$/i.test(v)?true:/^false$/i.test(v)?false:bad('VALUE!'):!!v}
function cmp(a,b){a=get(a);b=get(b);if(a===null)a=Y(b)==='string'?'':Y(b)==='boolean'?false:0;if(b===null)b=Y(a)==='string'?'':Y(a)==='boolean'?false:0;let r=v=>Y(v)==='number'?0:Y(v)==='string'?1:2,x=r(a),y=r(b);if(x!==y)return x-y;if(x===1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0}
const key=(c,r)=>String.fromCharCode(c+64)+r,box=n=>n[0]==='r'?[n[1],n[2],n[1],n[2]]:n[0]==='g'?n.slice(1):null;
function P(s){
let ts=s.match(/"(?:[^"]|"")*"|\$?[a-z]\$?\d+|[a-z_][a-z_0-9.]*|\d+(?:\.\d+)?|<>|<=|>=|[^\s]/gi)||[],i=0;
const ref=t=>{t=t.replace(/\$/g,'').toUpperCase();return[t.charCodeAt(0)-64,+t.slice(1)]};
function at(){let t=ts[i++];if(t==='+'||t==='-')return['u',t,at()];if(t==='('){let n=ex(0);i++;return n}if(t[0]==='"')return['v',t.slice(1,-1).replace(/""/g,'"')];if(/^\d/.test(t))return['v',+t];t=t.toUpperCase();if(ts[i]==='('){i++;let a=[];if(ts[i]!==')'){do{a.push(ex(0))}while(ts[i++]===',');i--}i++;return['c',t,...a]}if(/^\$?[A-Z]\$?\d+$/.test(t)){let a=ref(t);if(ts[i]!==':')return['r',...a];i++;let b=ref(ts[i++]);return['g',...a.map((v,i)=>Math.min(v,b[i])),...a.map((v,i)=>Math.max(v,b[i]))]}return t==='TRUE'||t==='FALSE'?['v',t==='TRUE']:['x']}
const p={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
function ex(min){let a=at();while(ts[i]==='%'){i++;a=['u','%',a]}while(p[ts[i]]>=min){let op=ts[i++];a=['b',op,a,ex(p[op]+1)]}return a}return ex(1)
}
function run(src){
let D=new Map,F=new Map,M=new Map,G=new Map,C=new Set;
for(let line of src.split(/\r?\n/)){if(!line)continue;let k=line.indexOf('\t'),id=line.slice(0,k),v=line.slice(k+1);if(v[0]==='=')F.set(id,P(v.slice(1)));else D.set(id,v[0]==="'"?v.slice(1):v==='TRUE'||v==='FALSE'?v==='TRUE':/^-?\d+(\.\d+)?$/.test(v)?+v:v)}
function each(q,f){for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)f(c,r)}
function links(n,out){let q=box(n);if(q)each(q,(c,r)=>{let k=key(c,r);if(F.has(k))out.add(k)});else for(let a of n.slice(1))if(Array.isArray(a))links(a,out)}
for(let[k,n]of F){let set=new Set;links(n,set);G.set(k,set)}
let seq=0,ix=new Map,low=new Map,S=[],A=new Set;
function visit(k){ix.set(k,seq);low.set(k,seq++);S.push(k);A.add(k);for(let j of G.get(k)){if(!ix.has(j)){visit(j);low.set(k,Math.min(low.get(k),low.get(j)))}else if(A.has(j))low.set(k,Math.min(low.get(k),ix.get(j)))}if(low.get(k)===ix.get(k)){let gs=[],j;do{j=S.pop();A.delete(j);gs.push(j)}while(j!==k);if(gs.length>1||G.get(k).has(k))for(let j of gs)C.add(j)}}
for(let k of F.keys())if(!ix.has(k))visit(k);
function cell(c,r){let k=key(c,r);if(C.has(k))bad('CIRC!');if(!F.has(k))return D.has(k)?D.get(k):null;if(!M.has(k))M.set(k,ok(()=>ev(F.get(k))??0));return get(M.get(k))}
function vs(q){let a=[];each(q,(c,r)=>a.push(ok(()=>cell(c,r))));return a}
function find(v,a,t){let hit=-1;for(let i=0;i<a.length;i++){let x=a[i];if(x===null||Y(x)!==Y(v)||Y(x)==='object')continue;let o=cmp(x,v);if(!t){if(!o)return i}else{if(t>0?o>0:o<0)break;hit=i}}return hit<0?bad('N/A'):hit}
function ev(n){let[tag,op,a,b]=n;
if(tag==='v')return op;
if(tag==='x')bad('NAME?');
if(tag==='r')return cell(op,a);
if(tag==='g')bad('VALUE!');
if(tag==='u'){let v=ev(a);return op==='+'?v:op==='%'?N(v)/100:-N(v)}
if(tag==='b'){let x=ok(()=>ev(a)),y=ok(()=>ev(b));if(op==='&')return T(x)+T(y);if(['=','<>','<','>','<=','>='].includes(op)){let c=cmp(x,y);return op==='='?c===0:op==='<>'?c!==0:op==='<'?c<0:op==='>'?c>0:op==='<='?c<=0:c>=0}x=N(x);y=N(y);if(op==='/'&&y===0||op==='^'&&x===0&&y<0)bad('DIV/0!');if(op==='^'&&x===0&&y===0)bad('NUM!');return fin(op==='+'?x+y:op==='-'?x-y:op==='*'?x*y:op==='/'?x/y:Math.pow(x,y))}
let as=n.slice(2),l=as.length,v=i=>ev(as[i]),num=i=>Math.trunc(N(v(i))),q;
let h={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11}[op];
if(h){if(l<(h/10|0)||l>h%10)bad('VALUE!')}
else if(!ag.includes(op))bad('NAME?');
if(op==='IF')return B(v(0))?v(1):l===3?v(2):false;
if(ag.includes(op)){let ns=[],s='',ct=0;for(let arg of as){q=box(arg);for(let x of q?vs(q):[ok(()=>ev(arg))]){if(op==='COUNT'){if(Y(x)==='number'||!q&&x!==null&&!ok(()=>N(x)).e&&Y(x)!=='object')ct++;continue}if(op==='CONCAT'){s+=T(x);continue}get(x);if(!q)ns.push(N(x));else if(Y(x)==='number')ns.push(x)}}if(op==='COUNT')return ct;if(op==='CONCAT')return s;if(op==='MIN'||op==='MAX')return ns.length?ns.reduce((a,b)=>Math[op.toLowerCase()](a,b)):0;let sum=ns.reduce((a,b)=>a+b,0);return fin(op==='AVERAGE'?ns.length?sum/ns.length:bad('DIV/0!'):sum)}
if(op==='VLOOKUP'||op==='MATCH'){
let x=v(0);if(x===null)bad('N/A');
q=box(as[1]);if(!q)bad('VALUE!');
let t=op==='MATCH'?(l===3?Math.sign(num(2)):1):num(2);
if(op==='VLOOKUP'){
let approx=l===4?B(v(3)):true;
if(t<1)bad('VALUE!');if(t>q[2]-q[0]+1)bad('REF!');
let k=find(x,vs([q[0],q[1],q[0],q[3]]),+approx);
return cell(q[0]+t-1,q[1]+k)}
if(q[0]!==q[2]&&q[1]!==q[3])bad('N/A');
return find(x,vs(q),t)+1}
if(op==='INDEX'){
q=box(as[0]);if(!q)bad('VALUE!');
let r=num(1),c=l===3?num(2):1;
if(l===2&&q[1]===q[3]&&q[0]!==q[2]){c=r;r=1}
if(r<1||c<1)bad('VALUE!');
if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)bad('REF!');
return cell(q[0]+c-1,q[1]+r-1)}
if(op==='LEN')return T(v(0)).length;
if(op==='LEFT'||op==='RIGHT'){let s=T(v(0)),k=l===2?num(1):1;if(k<0)bad('VALUE!');return op==='LEFT'?s.slice(0,k):k?s.slice(-k):''}
if(op==='DATE'){let y=num(0),m=num(1),d=num(2);if(y<1900||y>9999)bad('NUM!');let s=Date.UTC(y,m-1,d)/864e5+25569;return s<61||s>2958465?bad('NUM!'):fin(s)}
let s=Math.floor(N(v(0)));if(s<61||s>2958465)bad('NUM!');let d=new Date((s-25569)*864e5);return op==='YEAR'?d.getUTCFullYear():op==='MONTH'?d.getUTCMonth()+1:d.getUTCDate();
}
return [...F.keys()].map(k=>{let x=ok(()=>cell(k.charCodeAt(0)-64,+k.slice(1)));return k+'\t'+(x&&Y(x)==='object'?x.e:Y(x)==='string'?JSON.stringify(x):Y(x)==='boolean'?x?'TRUE':'FALSE':String(x??0))+'\n'}).join('');
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(let id of readdirSync(I).sort()){mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'values.txt'),run(readFileSync(join(I,id,'workbook.txt'),'utf8')))}
